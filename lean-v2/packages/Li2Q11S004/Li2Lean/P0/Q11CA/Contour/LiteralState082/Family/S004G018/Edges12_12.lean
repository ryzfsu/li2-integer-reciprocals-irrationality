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
def q11EdgeS004G018082F03U : Rat := ((7972480012586680473429 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082F03LogArgument : Rat := ((64713973633101181094131618180198875575018041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082F03AtanArgument : Rat := ((7972480012586680473429 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082F03U_exact : q11EdgeS004G018082X + frequencyEdge 3 = q11EdgeS004G018082F03U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 2 + (7 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (7972480012586680473429 : Int) * 1425974688813266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G018082X + frequencyEdge 3) = N3.frac (7972480012586680473429) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082F03U = N3.frac (7972480012586680473429) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7972480012586680473429 : Int) * 1425974688813266605000 = (7972480012586680473429 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X + frequencyEdge 3) = q11EdgeS004G018082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082F03LogArgument_exact : q11EdgeS004G018082F03U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082F03LogArgument := by
  have hBridge1 : q11EdgeS004G018082F03U = N3.frac (7972480012586680473429) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7972480012586680473429 : Int) * (7972480012586680473429 : Int) * (2033403813136092531312791050808226025000000 : Int) = (63560437551094116840030993180198875575018041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082F03U * q11EdgeS004G018082F03U) = N3.frac (63560437551094116840030993180198875575018041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03U ^ 2) = (q11EdgeS004G018082F03U * q11EdgeS004G018082F03U) := pow_two q11EdgeS004G018082F03U
  have hBridge8 : (q11EdgeS004G018082F03U ^ 2) = N3.frac (63560437551094116840030993180198875575018041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((63560437551094116840030993180198875575018041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (64713973633101181094131618180198875575018041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082F03U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (64713973633101181094131618180198875575018041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082F03LogArgument = N3.frac (64713973633101181094131618180198875575018041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64713973633101181094131618180198875575018041 : Int) * 2033403813136092531312791050808226025000000 = (64713973633101181094131618180198875575018041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082F03U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082F03AtanArgument_exact : q11EdgeS004G018082F03U / q11EdgeS004G018082Y = q11EdgeS004G018082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G018082F03U = N3.frac (7972480012586680473429) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7972480012586680473429 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (7972480012586680473429 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082F03U / q11EdgeS004G018082Y) = N3.frac (7972480012586680473429) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082F03AtanArgument = N3.frac (7972480012586680473429) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7972480012586680473429 : Int) * 1074027970775000000000 = (7972480012586680473429 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082F03U / q11EdgeS004G018082Y) = q11EdgeS004G018082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082F03LogK : Int := 5
def q11EdgeS004G018082F03LogDown : Rat := ((546756917741 : Rat) / 549755813888)
def q11EdgeS004G018082F03LogUp : Rat := ((1093513835483 : Rat) / 1099511627776)
def q11EdgeS004G018082F03LogY : Rat := ((-2998896147 : Rat) / 1096512731629)
theorem q11EdgeS004G018082F03LogK_exact : logRed q11EdgeS004G018082F03LogArgument = q11EdgeS004G018082F03LogK := by
  have hBridge1 : q11EdgeS004G018082F03LogArgument = N3.frac (64713973633101181094131618180198875575018041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (422869333798448696333406064779452798119561 : Int) * 64713973633101181094131618180198875575018041 + (-13458003147674995206625541795701322257763418 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082F03LogArgument.num = (64713973633101181094131618180198875575018041 : Int) ∧ q11EdgeS004G018082F03LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (422869333798448696333406064779452798119561) (-13458003147674995206625541795701322257763418) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 64713973633101181094131618180198875575018041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64713973633101181094131618180198875575018041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64713973633101181094131618180198875575018041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65068922020354961002009313625863232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64713973633101181094131618180198875575018041 : Int) * 1 * (65068922020354961002009313625863232800000000 : Int) = (64713973633101181094131618180198875575018041 : Int) * 2033403813136092531312791050808226025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082F03LogArgument / pow2z (5 : Int)) = N3.frac (64713973633101181094131618180198875575018041) (65068922020354961002009313625863232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (65068922020354961002009313625863232800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65068922020354961002009313625863232799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64713973633101181094131618180198875575018041 : Int) * 3 ≤ (4 : Int) * 65068922020354961002009313625863232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66133767182116300725642399962856304474945877 rfl
  have hBridge42 : (q11EdgeS004G018082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (65068922020354961002009313625863232800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65068922020354961002009313625863232799999999 rfl
  have hInt45 : (2 : Int) * 65068922020354961002009313625863232800000000 ≤ (64713973633101181094131618180198875575018041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64004076858593621278376227288870161125054123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G018082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64713973633101181094131618180198875575018041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G018082F03LogDown_exact : rdn (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK) = q11EdgeS004G018082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogArgument = N3.frac (64713973633101181094131618180198875575018041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (65068922020354961002009313625863232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64713973633101181094131618180198875575018041 : Int) * 1 * (65068922020354961002009313625863232800000000 : Int) = (64713973633101181094131618180198875575018041 : Int) * 2033403813136092531312791050808226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK) = N3.frac (64713973633101181094131618180198875575018041) (65068922020354961002009313625863232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (65068922020354961002009313625863232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1093513835482 : Int) * 65068922020354961002009313625863232800000000 ≤ (64713973633101181094131618180198875575018041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26702339323073734795432522601108050876706816 rfl
  have hInt18 : (64713973633101181094131618180198875575018041 : Int) * 1099511627776 < ((1093513835482 : Int)+1) * 65068922020354961002009313625863232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38366582697281226206576791024755181923293183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK)) = N3.frac (1093513835482) 1099511627776 := root129_rdn_cert (1093513835482 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F03LogDown = N3.frac (546756917741) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1093513835482 : Int) * 549755813888 = (546756917741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK)) = q11EdgeS004G018082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F03LogUp_exact : rup (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK) = q11EdgeS004G018082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogArgument = N3.frac (64713973633101181094131618180198875575018041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (65068922020354961002009313625863232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64713973633101181094131618180198875575018041 : Int) * 1 * (65068922020354961002009313625863232800000000 : Int) = (64713973633101181094131618180198875575018041 : Int) * 2033403813136092531312791050808226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK) = N3.frac (64713973633101181094131618180198875575018041) (65068922020354961002009313625863232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (65068922020354961002009313625863232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1093513835483 : Int)-1) * 65068922020354961002009313625863232800000000 < (64713973633101181094131618180198875575018041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702339323073734795432522601108050876706815 rfl
  have hInt18 : (64713973633101181094131618180198875575018041 : Int) * 1099511627776 ≤ (1093513835483 : Int) * 65068922020354961002009313625863232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38366582697281226206576791024755181923293184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK)) = N3.frac (1093513835483) 1099511627776 := root129_rup_cert (1093513835483 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F03LogUp = N3.frac (1093513835483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1093513835483 : Int) * 1099511627776 = (1093513835483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082F03LogArgument / pow2z q11EdgeS004G018082F03LogK)) = q11EdgeS004G018082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F03LogY_exact : logCoordinate q11EdgeS004G018082F03LogDown = q11EdgeS004G018082F03LogY := by
  have hBridge1 : q11EdgeS004G018082F03LogDown = N3.frac (546756917741) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((546756917741 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-2998896147 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082F03LogDown - (1 : Rat)) = N3.frac (-2998896147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((546756917741 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1096512731629 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082F03LogDown + (1 : Rat)) = N3.frac (1096512731629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2998896147 : Int) * 549755813888 * (1096512731629 : Int) = (-2998896147 : Int) * 549755813888 * (1096512731629 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082F03LogDown - (1 : Rat)) / (q11EdgeS004G018082F03LogDown + (1 : Rat))) = N3.frac (-2998896147) (1096512731629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082F03LogDown = ((q11EdgeS004G018082F03LogDown - (1 : Rat)) / (q11EdgeS004G018082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082F03LogDown = N3.frac (-2998896147) (1096512731629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt23 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2998896147 : Int) * 1096512731629 = (-2998896147 : Int) * 1096512731629 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082F03LogDown = q11EdgeS004G018082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082F03LogH0 : Rat := ((138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356 : Rat) / 138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055)
def q11EdgeS004G018082F03LogH1 : Rat := ((114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967 : Rat) / 344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565)
def q11EdgeS004G018082F03LogH2 : Rat := ((19119524065930051464008032415212138947033250621050988816986171553250327456 : Rat) / 95597109572156280213659503090363817340109387915794290878815721255008054655)
def q11EdgeS004G018082F03LogH3 : Rat := ((2271704751073218627547757226296362492303777570145 : Rat) / 15901840744870641408607389274230892324340898805691)
def q11EdgeS004G018082F03LogH4 : Rat := ((13225822817272309569940532 : Rat) / 119031676891824646322370459)
def q11EdgeS004G018082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F03LogP1 : Rat := ((8993378100491445609 : Rat) / 1202340170624491376993641)
def q11EdgeS004G018082F03LogP2 : Rat := ((80880849658399122354885044586605380881 : Rat) / 1445621885897331037146126297657353847667354436881)
def q11EdgeS004G018082F03LogP3 : Rat := ((727392062066987686462452986653462380619200540749740001529 : Rat) / 1738129264948296003884718238006614860729261598468987106887558568272873721)
def q11EdgeS004G018082F03LogP4 : Rat := ((6541711841464561427325367724817882126694362274288862117286760406543080336161 : Rat) / 2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161)
def q11EdgeS004G018082F03LogP5 : Rat := ((58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049 : Rat) / 2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201)
def q11EdgeS004G018082F03LogP6 : Rat := ((529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841 : Rat) / 3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841)
theorem q11EdgeS004G018082F03LogH6_exact : hsum (q11EdgeS004G018082F03LogY ^ 2) 6 0 = q11EdgeS004G018082F03LogH6 := by
  have hBridge1 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt2 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge6 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge8 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082F03LogH5_exact : hsum (q11EdgeS004G018082F03LogY ^ 2) 5 1 = q11EdgeS004G018082F03LogH5 := by
  have hBridge1 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt2 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge6 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge8 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8993378100491445609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1202340170624491376993641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH6)) = q11EdgeS004G018082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 5 0 q11EdgeS004G018082F03LogH6 q11EdgeS004G018082F03LogH5 q11EdgeS004G018082F03LogH6_exact hBridge32
theorem q11EdgeS004G018082F03LogH4_exact : hsum (q11EdgeS004G018082F03LogY ^ 2) 4 2 = q11EdgeS004G018082F03LogH4 := by
  have hBridge1 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt2 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge6 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge8 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogH4 = N3.frac (13225822817272309569940532) (119031676891824646322370459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13225741876869405146930051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8993378100491445609 : Int) * (1 : Int) * (13225741876869405146930051 : Int) = (8993378100491445609 : Int) * 1202340170624491376993641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH5) = N3.frac (8993378100491445609) (13225741876869405146930051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13225741876869405146930051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119031676891824646322370459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13225741876869405146930051 + (8993378100491445609 : Int) * 9) * (119031676891824646322370459 : Int) = (13225822817272309569940532 : Int) * 9 * 13225741876869405146930051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH5)) = N3.frac (13225822817272309569940532) (119031676891824646322370459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119031676891824646322370459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119031676891824646322370459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13225822817272309569940532 : Int) * 119031676891824646322370459 = (13225822817272309569940532 : Int) * 119031676891824646322370459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH5)) = q11EdgeS004G018082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 4 1 q11EdgeS004G018082F03LogH5 q11EdgeS004G018082F03LogH4 q11EdgeS004G018082F03LogH5_exact hBridge32
theorem q11EdgeS004G018082F03LogH3_exact : hsum (q11EdgeS004G018082F03LogY ^ 2) 3 3 = q11EdgeS004G018082F03LogH3 := by
  have hBridge1 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt2 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge6 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge8 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogH3 = N3.frac (2271704751073218627547757226296362492303777570145) (15901840744870641408607389274230892324340898805691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F03LogH4 = N3.frac (13225822817272309569940532) (119031676891824646322370459) := rfl
  have hInt19 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119031676891824646322370459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15901840744870641408607389274230892324340898805691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8993378100491445609 : Int) * (13225822817272309569940532 : Int) * (15901840744870641408607389274230892324340898805691 : Int) = (13216091698426318130187120520731683649169332 : Int) * 1202340170624491376993641 * 119031676891824646322370459 := rfl
  have hBridge23 : ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH4) = N3.frac (13216091698426318130187120520731683649169332) (15901840744870641408607389274230892324340898805691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15901840744870641408607389274230892324340898805691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15901840744870641408607389274230892324340898805691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15901840744870641408607389274230892324340898805691 + (13216091698426318130187120520731683649169332 : Int) * 7) * (15901840744870641408607389274230892324340898805691 : Int) = (2271704751073218627547757226296362492303777570145 : Int) * 7 * 15901840744870641408607389274230892324340898805691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH4)) = N3.frac (2271704751073218627547757226296362492303777570145) (15901840744870641408607389274230892324340898805691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15901840744870641408607389274230892324340898805691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15901840744870641408607389274230892324340898805691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2271704751073218627547757226296362492303777570145 : Int) * 15901840744870641408607389274230892324340898805691 = (2271704751073218627547757226296362492303777570145 : Int) * 15901840744870641408607389274230892324340898805691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH4)) = q11EdgeS004G018082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 3 2 q11EdgeS004G018082F03LogH4 q11EdgeS004G018082F03LogH3 q11EdgeS004G018082F03LogH4_exact hBridge32
theorem q11EdgeS004G018082F03LogH2_exact : hsum (q11EdgeS004G018082F03LogY ^ 2) 2 4 = q11EdgeS004G018082F03LogH2 := by
  have hBridge1 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt2 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge6 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge8 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogH2 = N3.frac (19119524065930051464008032415212138947033250621050988816986171553250327456) (95597109572156280213659503090363817340109387915794290878815721255008054655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F03LogH3 = N3.frac (2271704751073218627547757226296362492303777570145) (15901840744870641408607389274230892324340898805691) := rfl
  have hInt19 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15901840744870641408607389274230892324340898805691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19119421914431256042731900618072763468021877583158858175763144251001610931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8993378100491445609 : Int) * (2271704751073218627547757226296362492303777570145 : Int) * (19119421914431256042731900618072763468021877583158858175763144251001610931 : Int) = (20430299759084255226359427875095802274607578426128244605460449743305 : Int) * 1202340170624491376993641 * 15901840744870641408607389274230892324340898805691 := rfl
  have hBridge23 : ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH3) = N3.frac (20430299759084255226359427875095802274607578426128244605460449743305) (19119421914431256042731900618072763468021877583158858175763144251001610931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19119421914431256042731900618072763468021877583158858175763144251001610931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95597109572156280213659503090363817340109387915794290878815721255008054655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19119421914431256042731900618072763468021877583158858175763144251001610931 + (20430299759084255226359427875095802274607578426128244605460449743305 : Int) * 5) * (95597109572156280213659503090363817340109387915794290878815721255008054655 : Int) = (19119524065930051464008032415212138947033250621050988816986171553250327456 : Int) * 5 * 19119421914431256042731900618072763468021877583158858175763144251001610931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH3)) = N3.frac (19119524065930051464008032415212138947033250621050988816986171553250327456) (95597109572156280213659503090363817340109387915794290878815721255008054655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95597109572156280213659503090363817340109387915794290878815721255008054655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95597109572156280213659503090363817340109387915794290878815721255008054655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19119524065930051464008032415212138947033250621050988816986171553250327456 : Int) * 95597109572156280213659503090363817340109387915794290878815721255008054655 = (19119524065930051464008032415212138947033250621050988816986171553250327456 : Int) * 95597109572156280213659503090363817340109387915794290878815721255008054655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH3)) = q11EdgeS004G018082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 2 3 q11EdgeS004G018082F03LogH3 q11EdgeS004G018082F03LogH2 q11EdgeS004G018082F03LogH3_exact hBridge32
theorem q11EdgeS004G018082F03LogH1_exact : hsum (q11EdgeS004G018082F03LogY ^ 2) 1 5 = q11EdgeS004G018082F03LogH1 := by
  have hBridge1 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt2 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge6 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge8 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogH1 = N3.frac (114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967) (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F03LogH2 = N3.frac (19119524065930051464008032415212138947033250621050988816986171553250327456) (95597109572156280213659503090363817340109387915794290878815721255008054655) := rfl
  have hInt19 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95597109572156280213659503090363817340109387915794290878815721255008054655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114940245034194579811986857537840293010714464226821818855960524854312631785351750376131613715448855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8993378100491445609 : Int) * (19119524065930051464008032415212138947033250621050988816986171553250327456 : Int) * (114940245034194579811986857537840293010714464226821818855960524854312631785351750376131613715448855 : Int) = (171949109026354487116653927240189726331591566596188736404740374669060437384184696706063340704 : Int) * 1202340170624491376993641 * 95597109572156280213659503090363817340109387915794290878815721255008054655 := rfl
  have hBridge23 : ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH2) = N3.frac (171949109026354487116653927240189726331591566596188736404740374669060437384184696706063340704) (114940245034194579811986857537840293010714464226821818855960524854312631785351750376131613715448855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114940245034194579811986857537840293010714464226821818855960524854312631785351750376131613715448855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114940245034194579811986857537840293010714464226821818855960524854312631785351750376131613715448855 + (171949109026354487116653927240189726331591566596188736404740374669060437384184696706063340704 : Int) * 3) * (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 : Int) = (114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967 : Int) * 3 * 114940245034194579811986857537840293010714464226821818855960524854312631785351750376131613715448855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH2)) = N3.frac (114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967) (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967 : Int) * 344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 = (114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967 : Int) * 344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH2)) = q11EdgeS004G018082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 1 4 q11EdgeS004G018082F03LogH2 q11EdgeS004G018082F03LogH1 q11EdgeS004G018082F03LogH2_exact hBridge32
theorem q11EdgeS004G018082F03LogH0_exact : hsum (q11EdgeS004G018082F03LogY ^ 2) 0 6 = q11EdgeS004G018082F03LogH0 := by
  have hBridge1 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt2 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge6 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge8 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F03LogH0 = N3.frac (138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356) (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F03LogH1 = N3.frac (114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967) (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565) := rfl
  have hInt19 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8993378100491445609 : Int) * (114940760881521658875448207499622013579893459001521607422169739075436638966663902930221731905470967 : Int) * (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) = (344568573921900237945489775168030424896642180750369767327152701389997748113900276883689074778864522781647203269711301 : Int) * 1202340170624491376993641 * 344820735102583739435960572613520879032143392680465456567881574562937895356055251128394841146346565 := rfl
  have hBridge23 : ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH1) = N3.frac (344568573921900237945489775168030424896642180750369767327152701389997748113900276883689074778864522781647203269711301) (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 + (344568573921900237945489775168030424896642180750369767327152701389997748113900276883689074778864522781647203269711301 : Int) * 1) * (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) = (138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356 : Int) * 1 * 138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH1)) = N3.frac (138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356) (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356 : Int) * 138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 = (138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356 : Int) * 138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F03LogY ^ 2) * q11EdgeS004G018082F03LogH1)) = q11EdgeS004G018082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 0 5 q11EdgeS004G018082F03LogH1 q11EdgeS004G018082F03LogH0 q11EdgeS004G018082F03LogH1_exact hBridge32
theorem q11EdgeS004G018082F03LogP0_exact : (q11EdgeS004G018082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F03LogP0 := by
  have hBridge1 : q11EdgeS004G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082F03LogP1_exact : (q11EdgeS004G018082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F03LogP1 := by
  have hBridge1 : q11EdgeS004G018082F03LogP1 = N3.frac (8993378100491445609) (1202340170624491376993641) := rfl
  have hBridge2 : q11EdgeS004G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt4 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge8 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge10 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8993378100491445609 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1 * 1202340170624491376993641 := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogP0 * (q11EdgeS004G018082F03LogY ^ 2)) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8993378100491445609 : Int) * 1202340170624491376993641 = (8993378100491445609 : Int) * 1202340170624491376993641 := rfl
  have hBridge19 : (q11EdgeS004G018082F03LogP0 * (q11EdgeS004G018082F03LogY ^ 2)) = q11EdgeS004G018082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 0 q11EdgeS004G018082F03LogP0 q11EdgeS004G018082F03LogP1 q11EdgeS004G018082F03LogP0_exact hBridge19
theorem q11EdgeS004G018082F03LogP2_exact : (q11EdgeS004G018082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F03LogP2 := by
  have hBridge1 : q11EdgeS004G018082F03LogP2 = N3.frac (80880849658399122354885044586605380881) (1445621885897331037146126297657353847667354436881) := rfl
  have hBridge2 : q11EdgeS004G018082F03LogP1 = N3.frac (8993378100491445609) (1202340170624491376993641) := rfl
  have hBridge3 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt4 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge8 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge10 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge9.trans hBridge8
  have hInt11 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1445621885897331037146126297657353847667354436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8993378100491445609 : Int) * (8993378100491445609 : Int) * (1445621885897331037146126297657353847667354436881 : Int) = (80880849658399122354885044586605380881 : Int) * 1202340170624491376993641 * 1202340170624491376993641 := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogP1 * (q11EdgeS004G018082F03LogY ^ 2)) = N3.frac (80880849658399122354885044586605380881) (1445621885897331037146126297657353847667354436881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1445621885897331037146126297657353847667354436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1445621885897331037146126297657353847667354436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80880849658399122354885044586605380881 : Int) * 1445621885897331037146126297657353847667354436881 = (80880849658399122354885044586605380881 : Int) * 1445621885897331037146126297657353847667354436881 := rfl
  have hBridge19 : (q11EdgeS004G018082F03LogP1 * (q11EdgeS004G018082F03LogY ^ 2)) = q11EdgeS004G018082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 1 q11EdgeS004G018082F03LogP1 q11EdgeS004G018082F03LogP2 q11EdgeS004G018082F03LogP1_exact hBridge19
theorem q11EdgeS004G018082F03LogP3_exact : (q11EdgeS004G018082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F03LogP3 := by
  have hBridge1 : q11EdgeS004G018082F03LogP3 = N3.frac (727392062066987686462452986653462380619200540749740001529) (1738129264948296003884718238006614860729261598468987106887558568272873721) := rfl
  have hBridge2 : q11EdgeS004G018082F03LogP2 = N3.frac (80880849658399122354885044586605380881) (1445621885897331037146126297657353847667354436881) := rfl
  have hBridge3 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt4 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge8 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge10 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge9.trans hBridge8
  have hInt11 : (1445621885897331037146126297657353847667354436881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1738129264948296003884718238006614860729261598468987106887558568272873721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80880849658399122354885044586605380881 : Int) * (8993378100491445609 : Int) * (1738129264948296003884718238006614860729261598468987106887558568272873721 : Int) = (727392062066987686462452986653462380619200540749740001529 : Int) * 1445621885897331037146126297657353847667354436881 * 1202340170624491376993641 := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogP2 * (q11EdgeS004G018082F03LogY ^ 2)) = N3.frac (727392062066987686462452986653462380619200540749740001529) (1738129264948296003884718238006614860729261598468987106887558568272873721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1738129264948296003884718238006614860729261598468987106887558568272873721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1738129264948296003884718238006614860729261598468987106887558568272873721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (727392062066987686462452986653462380619200540749740001529 : Int) * 1738129264948296003884718238006614860729261598468987106887558568272873721 = (727392062066987686462452986653462380619200540749740001529 : Int) * 1738129264948296003884718238006614860729261598468987106887558568272873721 := rfl
  have hBridge19 : (q11EdgeS004G018082F03LogP2 * (q11EdgeS004G018082F03LogY ^ 2)) = q11EdgeS004G018082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 2 q11EdgeS004G018082F03LogP2 q11EdgeS004G018082F03LogP3 q11EdgeS004G018082F03LogP2_exact hBridge19
theorem q11EdgeS004G018082F03LogP4_exact : (q11EdgeS004G018082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F03LogP4 := by
  have hBridge1 : q11EdgeS004G018082F03LogP4 = N3.frac (6541711841464561427325367724817882126694362274288862117286760406543080336161) (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161) := rfl
  have hBridge2 : q11EdgeS004G018082F03LogP3 = N3.frac (727392062066987686462452986653462380619200540749740001529) (1738129264948296003884718238006614860729261598468987106887558568272873721) := rfl
  have hBridge3 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt4 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge8 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge10 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge9.trans hBridge8
  have hInt11 : (1738129264948296003884718238006614860729261598468987106887558568272873721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (727392062066987686462452986653462380619200540749740001529 : Int) * (8993378100491445609 : Int) * (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 : Int) = (6541711841464561427325367724817882126694362274288862117286760406543080336161 : Int) * 1738129264948296003884718238006614860729261598468987106887558568272873721 * 1202340170624491376993641 := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogP3 * (q11EdgeS004G018082F03LogY ^ 2)) = N3.frac (6541711841464561427325367724817882126694362274288862117286760406543080336161) (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6541711841464561427325367724817882126694362274288862117286760406543080336161 : Int) * 2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 = (6541711841464561427325367724817882126694362274288862117286760406543080336161 : Int) * 2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 := rfl
  have hBridge19 : (q11EdgeS004G018082F03LogP3 * (q11EdgeS004G018082F03LogY ^ 2)) = q11EdgeS004G018082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 3 q11EdgeS004G018082F03LogP3 q11EdgeS004G018082F03LogP4 q11EdgeS004G018082F03LogP3_exact hBridge19
theorem q11EdgeS004G018082F03LogP5_exact : (q11EdgeS004G018082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F03LogP5 := by
  have hBridge1 : q11EdgeS004G018082F03LogP5 = N3.frac (58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049) (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201) := rfl
  have hBridge2 : q11EdgeS004G018082F03LogP4 = N3.frac (6541711841464561427325367724817882126694362274288862117286760406543080336161) (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161) := rfl
  have hBridge3 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt4 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge8 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge10 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge9.trans hBridge8
  have hInt11 : (2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6541711841464561427325367724817882126694362274288862117286760406543080336161 : Int) * (8993378100491445609 : Int) * (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 : Int) = (58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049 : Int) * 2089822636985355996581579227960732600194808440487669433744736815532956941551850006838756613008161 * 1202340170624491376993641 := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogP4 * (q11EdgeS004G018082F03LogY ^ 2)) = N3.frac (58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049) (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049 : Int) * 2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 = (58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049 : Int) * 2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 := rfl
  have hBridge19 : (q11EdgeS004G018082F03LogP4 * (q11EdgeS004G018082F03LogY ^ 2)) = q11EdgeS004G018082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 4 q11EdgeS004G018082F03LogP4 q11EdgeS004G018082F03LogP5 q11EdgeS004G018082F03LogP4_exact hBridge19
theorem q11EdgeS004G018082F03LogP6_exact : (q11EdgeS004G018082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F03LogP6 := by
  have hBridge1 : q11EdgeS004G018082F03LogP6 = N3.frac (529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841) (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841) := rfl
  have hBridge2 : q11EdgeS004G018082F03LogP5 = N3.frac (58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049) (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201) := rfl
  have hBridge3 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hInt4 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge8 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge10 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge9.trans hBridge8
  have hInt11 : (2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58832088014752954226443766513393792189266571566899171664280897345298656797401627174640567367049 : Int) * (8993378100491445609 : Int) * (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 : Int) = (529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841 : Int) * 2512677705927897432683882300806623813964300554567223442519179048720153960213719888938461043149722828159204921825578104201 * 1202340170624491376993641 := rfl
  have hBridge15 : (q11EdgeS004G018082F03LogP5 * (q11EdgeS004G018082F03LogY ^ 2)) = N3.frac (529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841) (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841 : Int) * 3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 = (529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841 : Int) * 3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 := rfl
  have hBridge19 : (q11EdgeS004G018082F03LogP5 * (q11EdgeS004G018082F03LogY ^ 2)) = q11EdgeS004G018082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03LogY ^ 2) 5 q11EdgeS004G018082F03LogP5 q11EdgeS004G018082F03LogP6 q11EdgeS004G018082F03LogP5_exact hBridge19
def q11EdgeS004G018082F03LogPositive : QI := ⟨((3804602713039 : Rat) / 1099511627776), ((3804602713041 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082F03LogPositive_exact : logPos q11EdgeS004G018082F03LogArgument q11EdgeS004G018082F03LogK = q11EdgeS004G018082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082F03LogArgument q11EdgeS004G018082F03LogK q11EdgeS004G018082F03LogDown q11EdgeS004G018082F03LogUp q11EdgeS004G018082F03LogY q11EdgeS004G018082F03LogH0 q11EdgeS004G018082F03LogP6 q11EdgeS004G018082F03LogPositive
    q11EdgeS004G018082F03LogDown_exact q11EdgeS004G018082F03LogUp_exact q11EdgeS004G018082F03LogY_exact q11EdgeS004G018082F03LogH0_exact q11EdgeS004G018082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F03LogDown = N3.frac (546756917741) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082F03LogUp = N3.frac (1093513835483) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082F03LogY = N3.frac (-2998896147) (1096512731629) := rfl
  have hBridge7 : q11EdgeS004G018082F03LogH0 = N3.frac (138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356) (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055) := rfl
  have hBridge8 : q11EdgeS004G018082F03LogP6 = N3.frac (529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841) (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (546756917741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546756917740 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1096512731629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096512731628 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2998896147 : Int) * 1 < (0 : Int) * 1096512731629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2998896146 rfl
  have hBridge16 : q11EdgeS004G018082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082F03LogY) = N3.frac (2998896147) (1096512731629) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2998896147) (1096512731629))
  have hInt18 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2998896147 : Int) * (138197618394608280697851472034139477798461427143378039708322174832309857809502707791892241062309534413279052347610065442356 : Int) * (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 : Int) = (-414440305328167098559081250661459132430398016388397619845700373939274403695035530383172519560955249673346455721059129913499259002332 : Int) * 1096512731629 * 138197273826034358797613526544364309768036530501197289338554847679608467811754593891615357373234755548756270700406795731055 := rfl
  have hBridge22 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0) = N3.frac (-414440305328167098559081250661459132430398016388397619845700373939274403695035530383172519560955249673346455721059129913499259002332) (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-414440305328167098559081250661459132430398016388397619845700373939274403695035530383172519560955249673346455721059129913499259002332 : Int) * (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 : Int) = (-828880610656334197118162501322918264860796032776795239691400747878548807390071060766345039121910499346692911442118259826998518004664 : Int) * 1 * 151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) = N3.frac (-828880610656334197118162501322918264860796032776795239691400747878548807390071060766345039121910499346692911442118259826998518004664) (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3312667312580430689941777956165027837641677006371868103651306170304735138901266125843837683801655450399960788696261948863089831736711951506357308692832464989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2998896147 : Int) * (529099211958064466773553677217432868089329658651107248880721222093705147144094712413458386214825321212704922337841 : Int) * (3312667312580430689941777956165027837641677006371868103651306170304735138901266125843837683801655450399960788696261948863089831736711951506357308692832464989 : Int) = (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627 : Int) * 1096512731629 * 3021093341669703767471838214731354177570105411462178271637044985157617694123356782293708058861482640985486385124689457545076294185643123612385841 := rfl
  have hBridge32 : ((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) = N3.frac (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627) (3312667312580430689941777956165027837641677006371868103651306170304735138901266125843837683801655450399960788696261948863089831736711951506357308692832464989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1096512731629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2998896147 : Int) * (-2998896147 : Int) * (1202340170624491376993641 : Int) = (8993378100491445609 : Int) * 1096512731629 * 1096512731629 := rfl
  have hBridge37 : (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) = N3.frac (8993378100491445609) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082F03LogY ^ 2) = (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogY) := pow_two q11EdgeS004G018082F03LogY
  have hBridge39 : (q11EdgeS004G018082F03LogY ^ 2) = N3.frac (8993378100491445609) (1202340170624491376993641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1202340170624491376993641 - (8993378100491445609 : Int) * 1) * (1202340170624491376993641 : Int) = (1202331177246390885548032 : Int) * 1 * 1202340170624491376993641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2)) = N3.frac (1202331177246390885548032) (1202340170624491376993641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3312667312580430689941777956165027837641677006371868103651306170304735138901266125843837683801655450399960788696261948863089831736711951506357308692832464989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1202340170624491376993641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3312642534177121000308387628793252482547218926371761662791775816729063968531680123732473735577171558340625951552875094720433138474180832405529846584839241728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1202331177246390885548032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627 : Int) * 1202340170624491376993641 * (3312642534177121000308387628793252482547218926371761662791775816729063968531680123732473735577171558340625951552875094720433138474180832405529846584839241728 : Int) = (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627 : Int) * 3312667312580430689941777956165027837641677006371868103651306170304735138901266125843837683801655450399960788696261948863089831736711951506357308692832464989 * (1202331177246390885548032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))) = N3.frac (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627) (3312642534177121000308387628793252482547218926371761662791775816729063968531680123732473735577171558340625951552875094720433138474180832405529846584839241728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3312642534177121000308387628793252482547218926371761662791775816729063968531680123732473735577171558340625951552875094720433138474180832405529846584839241728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627 : Int) * (1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 : Int) = (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627 : Int) * 1 * 3312642534177121000308387628793252482547218926371761662791775816729063968531680123732473735577171558340625951552875094720433138474180832405529846584839241728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2)))) = N3.frac (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627) (1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G018082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G018082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1093513835483 : Int) * 549755813888 - (546756917741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G018082F03LogUp - q11EdgeS004G018082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1093513835482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (546756917741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1093513835482 : Int) = (1 : Int) * 1099511627776 * (546756917741 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082F03LogUp - q11EdgeS004G018082F03LogDown) / q11EdgeS004G018082F03LogDown) = N3.frac (1) (1093513835482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-828880610656334197118162501322918264860796032776795239691400747878548807390071060766345039121910499346692911442118259826998518004664 : Int) * 1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 - (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627 : Int) * 151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595) * (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) = (-498294500203568832699819020397971781974700182288110303917782945251803857047715631908401949952584313473467734441097917519596995509695667260695203161781935109 : Int) * 151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 * 1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) = N3.frac (-498294500203568832699819020397971781974700182288110303917782945251803857047715631908401949952584313473467734441097917519596995509695667260695203161781935109) (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-498294500203568832699819020397971781974700182288110303917782945251803857047715631908401949952584313473467734441097917519596995509695667260695203161781935109 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520) * (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 : Int) = (6012385749919360897721501784816170913524343455773609285422785740946243030235944616323835584924157650982540459399079467805439520795697938565632781293508110514864122127646159 : Int) * 91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) + ((q11EdgeS004G018082F03LogK : Rat) * L2.lo)) = N3.frac (6012385749919360897721501784816170913524343455773609285422785740946243030235944616323835584924157650982540459399079467805439520795697938565632781293508110514864122127646159) (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-828880610656334197118162501322918264860796032776795239691400747878548807390071060766345039121910499346692911442118259826998518004664 : Int) * 1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 + (1586713588121775854984819644105041109344249965141630745952164935517943638724493686859793425364477570062818159046885607198627 : Int) * 151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595) * (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) = (-498294500203568832699819020397797243480006786944061973756931390729775989551550052526347211809677339673208040135543340242806902976988757263200045744990086139 : Int) * 151535070226665838901580695957400810159084863411727616187669054616407493241466349903484713072692687898648803279246032668574134076038595 * 1656321267088560500154193814396626241273609463185880831395887908364531984265840061866236867788585779170312975776437547360216569237090416202764923292419620864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) = N3.frac (-498294500203568832699819020397797243480006786944061973756931390729775989551550052526347211809677339673208040135543340242806902976988757263200045744990086139) (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1093513835482 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-498294500203568832699819020397797243480006786944061973756931390729775989551550052526347211809677339673208040135543340242806902976988757263200045744990086139 : Int) * 1093513835482 + (1 : Int) * 91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520) * (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) = (-498294500120261546834783105491852456044236433178023695914755762648357904681315427440723019307922510990563718192115298940547796948281747623762613071865078779 : Int) * 91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 * 1093513835482 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) + ((q11EdgeS004G018082F03LogUp - q11EdgeS004G018082F03LogDown) / q11EdgeS004G018082F03LogDown)) = N3.frac (-498294500120261546834783105491852456044236433178023695914755762648357904681315427440723019307922510990563718192115298940547796948281747623762613071865078779) (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-498294500120261546834783105491852456044236433178023695914755762648357904681315427440723019307922510990563718192115298940547796948281747623762613071865078779 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520) * (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 : Int) = (6012385749920949858108169499189863873566779426996852213438557030485190387051287889091244437049664391924467780926385904493879562660091825993172456941818137080144280245043761 : Int) * 91097669689870827508480659791814443270048520475223445726773834960049259134621203402643027728372217854367213667704065104811911308039972891152070781083079147520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) + ((q11EdgeS004G018082F03LogUp - q11EdgeS004G018082F03LogDown) / q11EdgeS004G018082F03LogDown)) + ((q11EdgeS004G018082F03LogK : Rat) * L2.hi)) = N3.frac (6012385749920949858108169499189863873566779426996852213438557030485190387051287889091244437049664391924467780926385904493879562660091825993172456941818137080144280245043761) (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3804602713039 : Int) * 1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 ≤ (6012385749919360897721501784816170913524343455773609285422785740946243030235944616323835584924157650982540459399079467805439520795697938565632781293508110514864122127646159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1460069922838397052691407815930284338389554541677356329535061211637523066639517371210596329815629713914856513041830817029181770137533290834056658953606764029488733444112384 rfl
  have hInt115 : (6012385749919360897721501784816170913524343455773609285422785740946243030235944616323835584924157650982540459399079467805439520795697938565632781293508110514864122127646159 : Int) * 1099511627776 < ((3804602713039 : Int)+1) * 1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277480234515401384588878206099867854108624330912202190339012483736951633041215420740450189051333059491500559172373305605933115346017217496327991869663635970511266555887615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) + ((q11EdgeS004G018082F03LogK : Rat) * L2.lo))) = N3.frac (3804602713039) 1099511627776 := root129_rdn_cert (3804602713039 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3804602713041 : Int)-1) * 1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 < (6012385749920949858108169499189863873566779426996852213438557030485190387051287889091244437049664391924467780926385904493879562660091825993172456941818137080144280245043761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1469600186701199614855700642590632901814701337188882170755596357873817659663663821487143992867919719684926076896624086891375905732632805400097420423325341163985813463105535 rfl
  have hInt119 : (6012385749920949858108169499189863873566779426996852213438557030485190387051287889091244437049664391924467780926385904493879562660091825993172456941818137080144280245043761 : Int) * 1099511627776 ≤ (3804602713041 : Int) * 1737550157353798437280286022030152192498178872589558519874073695374474699680732791951046518866962773406357072214204122635114885483550508330384650823270400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267949970652598822424585379439519290683477535400676349118477337500657040017068970463902525999043053721430995317580035743738979750917702930287230399945058836014186536894464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) + ((q11EdgeS004G018082F03LogUp - q11EdgeS004G018082F03LogDown) / q11EdgeS004G018082F03LogDown)) + ((q11EdgeS004G018082F03LogK : Rat) * L2.hi))) = N3.frac (3804602713041) 1099511627776 := root129_rup_cert (3804602713041 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082F03LogPositive.lo = N3.frac (3804602713039) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082F03LogPositive.hi = N3.frac (3804602713041) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3804602713039 : Int) * 1099511627776 = (3804602713039 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) + ((q11EdgeS004G018082F03LogK : Rat) * L2.lo))) = q11EdgeS004G018082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3804602713041 : Int) * 1099511627776 = (3804602713041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082F03LogY * q11EdgeS004G018082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F03LogY) * q11EdgeS004G018082F03LogP6) / ((1 : Rat) - (q11EdgeS004G018082F03LogY ^ 2))))) + ((q11EdgeS004G018082F03LogUp - q11EdgeS004G018082F03LogDown) / q11EdgeS004G018082F03LogDown)) + ((q11EdgeS004G018082F03LogK : Rat) * L2.hi))) = q11EdgeS004G018082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082F03LogValue : QI := ⟨((3804602713039 : Rat) / 1099511627776), ((3804602713041 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082F03LogValue_exact : logI q11EdgeS004G018082F03LogArgument = q11EdgeS004G018082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082F03LogArgument q11EdgeS004G018082F03LogK q11EdgeS004G018082F03LogPositive q11EdgeS004G018082F03LogValue q11EdgeS004G018082F03LogK_exact q11EdgeS004G018082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F03LogArgument = N3.frac (64713973633101181094131618180198875575018041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (64713973633101181094131618180198875575018041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64713973633101181094131618180198875575018040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F03LogPositive.lo = N3.frac (3804602713039) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082F03LogPositive.hi = N3.frac (3804602713041) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082F03LogValue.lo = N3.frac (3804602713039) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082F03LogValue.hi = N3.frac (3804602713041) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3804602713039 : Int) * 1099511627776 = (3804602713039 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082F03LogPositive.lo = q11EdgeS004G018082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3804602713041 : Int) * 1099511627776 = (3804602713041 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082F03LogPositive.hi = q11EdgeS004G018082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082F03AtanMagnitude : Rat := ((7972480012586680473429 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082F03AtanReduced : Rat := ((1074027970775000000000 : Rat) / 7972480012586680473429)
def q11EdgeS004G018082F03AtanRatio : Rat := ((-3676368129486680473429 : Rat) / 32963948021121721893716)
def q11EdgeS004G018082F03AtanDown : Rat := ((-122625163217 : Rat) / 1099511627776)
def q11EdgeS004G018082F03AtanUp : Rat := ((-7664072701 : Rat) / 68719476736)
def q11EdgeS004G018082F03AtanIndex : Nat := 1
theorem q11EdgeS004G018082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082F03AtanArgument = q11EdgeS004G018082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082F03AtanArgument = N3.frac (7972480012586680473429) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (7972480012586680473429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7972480012586680473429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082F03AtanMagnitude = N3.frac (7972480012586680473429) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7972480012586680473429 : Int) * 1074027970775000000000 = (7972480012586680473429 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082F03AtanArgument = q11EdgeS004G018082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082F03AtanMagnitude = q11EdgeS004G018082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G018082F03AtanMagnitude = N3.frac (7972480012586680473429) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (7972480012586680473429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6898452041811680473428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (7972480012586680473429 : Int) = (1074027970775000000000 : Int) * 1 * (7972480012586680473429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082F03AtanMagnitude) = N3.frac (1074027970775000000000) (7972480012586680473429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082F03AtanReduced = N3.frac (1074027970775000000000) (7972480012586680473429) := rfl
  have hInt14 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 7972480012586680473429 = (1074027970775000000000 : Int) * 7972480012586680473429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082F03AtanMagnitude) = q11EdgeS004G018082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082F03AtanIndex_exact : atIdx q11EdgeS004G018082F03AtanReduced = q11EdgeS004G018082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G018082F03AtanReduced = N3.frac (1074027970775000000000) (7972480012586680473429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7972480012586680473429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7972480012586680473428 rfl
  have hInt12 : (1 : Int) * 7972480012586680473429 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 619743753613319526571 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7972480012586680473429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7972480012586680473428 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1074027970775000000000 : Int) * 8 < (3 : Int) * 7972480012586680473429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15325216271560041420286 rfl
  have hBridge25 : q11EdgeS004G018082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G018082F03AtanIndex]
theorem q11EdgeS004G018082F03AtanRatio_exact : (q11EdgeS004G018082F03AtanReduced - (q11EdgeS004G018082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082F03AtanReduced * ((q11EdgeS004G018082F03AtanIndex : Rat) / 4)) = q11EdgeS004G018082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G018082F03AtanReduced = N3.frac (1074027970775000000000) (7972480012586680473429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G018082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G018082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31889920050346721893716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 4 - (1 : Int) * 7972480012586680473429) * (31889920050346721893716 : Int) = (-3676368129486680473429 : Int) * 7972480012586680473429 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082F03AtanReduced - ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3676368129486680473429) (31889920050346721893716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (7972480012586680473429 : Int) = (268506992693750000000 : Int) * 7972480012586680473429 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082F03AtanReduced * ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (7972480012586680473429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7972480012586680473429 + (268506992693750000000 : Int) * 1) * (7972480012586680473429 : Int) = (8240987005280430473429 : Int) * 1 * 7972480012586680473429 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082F03AtanReduced * ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8240987005280430473429) (7972480012586680473429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31889920050346721893716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7972480012586680473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32963948021121721893716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8240987005280430473429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3676368129486680473429 : Int) * 7972480012586680473429 * (32963948021121721893716 : Int) = (-3676368129486680473429 : Int) * 31889920050346721893716 * (8240987005280430473429 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082F03AtanReduced - ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F03AtanReduced * ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3676368129486680473429) (32963948021121721893716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082F03AtanRatio = N3.frac (-3676368129486680473429) (32963948021121721893716) := rfl
  have hInt35 : (32963948021121721893716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32963948021121721893716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3676368129486680473429 : Int) * 32963948021121721893716 = (-3676368129486680473429 : Int) * 32963948021121721893716 := rfl
  have hBridge38 : ((q11EdgeS004G018082F03AtanReduced - ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F03AtanReduced * ((q11EdgeS004G018082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082F03AtanDown_exact : rdn q11EdgeS004G018082F03AtanRatio = q11EdgeS004G018082F03AtanDown := by
  have hBridge1 : q11EdgeS004G018082F03AtanRatio = N3.frac (-3676368129486680473429) (32963948021121721893716) := rfl
  have hInt2 : 0 < (32963948021121721893716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-122625163217 : Int) * 32963948021121721893716 ≤ (-3676368129486680473429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11046919990292720280468 rfl
  have hInt4 : (-3676368129486680473429 : Int) * 1099511627776 < ((-122625163217 : Int)+1) * 32963948021121721893716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21917028030829001613247 rfl
  have hBridge5 : (rdn q11EdgeS004G018082F03AtanRatio) = N3.frac (-122625163217) 1099511627776 := root129_rdn_cert (-122625163217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122625163217 : Int) * 1099511627776 = (-122625163217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082F03AtanRatio) = q11EdgeS004G018082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082F03AtanUp_exact : rup q11EdgeS004G018082F03AtanRatio = q11EdgeS004G018082F03AtanUp := by
  have hBridge1 : q11EdgeS004G018082F03AtanRatio = N3.frac (-3676368129486680473429) (32963948021121721893716) := rfl
  have hInt2 : 0 < (32963948021121721893716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-122625163216 : Int)-1) * 32963948021121721893716 < (-3676368129486680473429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11046919990292720280467 rfl
  have hInt4 : (-3676368129486680473429 : Int) * 1099511627776 ≤ (-122625163216 : Int) * 32963948021121721893716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21917028030829001613248 rfl
  have hBridge5 : (rup q11EdgeS004G018082F03AtanRatio) = N3.frac (-122625163216) 1099511627776 := root129_rup_cert (-122625163216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F03AtanUp = N3.frac (-7664072701) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122625163216 : Int) * 68719476736 = (-7664072701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082F03AtanRatio) = q11EdgeS004G018082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082F03AtanH0 : Rat := ((8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G018082F03AtanH1 : Rat := ((2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G018082F03AtanH2 : Rat := ((1213650817503009077687380326822445484002699435183631860422425910868947403813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G018082F03AtanH3 : Rat := ((143303159884535938153187045720652449830345939147519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082F03AtanH4 : Rat := ((13162851639874957913666135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F03AtanP1 : Rat := ((15036930653995889789089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082F03AtanP2 : Rat := ((226109283493081257803115974562245732903449921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082F03AtanP3 : Rat := ((3399989616110160405528459639833285121008138398578735382425163711969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082F03AtanP4 : Rat := ((51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082F03AtanP5 : Rat := ((768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082F03AtanP6 : Rat := ((11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082F03AtanH6_exact : hsum (-q11EdgeS004G018082F03AtanDown ^ 2) 6 0 = q11EdgeS004G018082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge8 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (-15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082F03AtanH5_exact : hsum (-q11EdgeS004G018082F03AtanDown ^ 2) 5 1 = q11EdgeS004G018082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge8 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (-15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15036930653995889789089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH6)) = q11EdgeS004G018082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F03AtanDown ^ 2) 5 0 q11EdgeS004G018082F03AtanH6 q11EdgeS004G018082F03AtanH5 q11EdgeS004G018082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_814489a214bb87b7 : q11EdgeS004G018082F03AtanH4 = N3.frac (13162851639874957913666135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanH4_exact : hsum (-q11EdgeS004G018082F03AtanDown ^ 2) 4 2 = q11EdgeS004G018082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge8 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (-15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F03AtanH4 = N3.frac (13162851639874957913666135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_814489a214bb87b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15036930653995889789089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15036930653995889789089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH5) = N3.frac (-15036930653995889789089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15036930653995889789089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13162851639874957913666135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH5)) = N3.frac (13162851639874957913666135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13162851639874957913666135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13162851639874957913666135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH5)) = q11EdgeS004G018082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F03AtanDown ^ 2) 4 1 q11EdgeS004G018082F03AtanH5 q11EdgeS004G018082F03AtanH4 q11EdgeS004G018082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2bef93edde0f1e37 : q11EdgeS004G018082F03AtanH3 = N3.frac (143303159884535938153187045720652449830345939147519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanH3_exact : hsum (-q11EdgeS004G018082F03AtanDown ^ 2) 3 3 = q11EdgeS004G018082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge8 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (-15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F03AtanH3 = N3.frac (143303159884535938153187045720652449830345939147519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bef93edde0f1e37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F03AtanH4 = N3.frac (13162851639874957913666135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_814489a214bb87b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15036930653995889789089 : Int) * (13162851639874957913666135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-197928887317635821282536102608509873655911801015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH4) = N3.frac (-197928887317635821282536102608509873655911801015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-197928887317635821282536102608509873655911801015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143303159884535938153187045720652449830345939147519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH4)) = N3.frac (143303159884535938153187045720652449830345939147519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143303159884535938153187045720652449830345939147519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143303159884535938153187045720652449830345939147519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH4)) = q11EdgeS004G018082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F03AtanDown ^ 2) 3 2 q11EdgeS004G018082F03AtanH4 q11EdgeS004G018082F03AtanH3 q11EdgeS004G018082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce0c7f9d05f58da7 : q11EdgeS004G018082F03AtanH2 = N3.frac (1213650817503009077687380326822445484002699435183631860422425910868947403813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanH2_exact : hsum (-q11EdgeS004G018082F03AtanDown ^ 2) 2 4 = q11EdgeS004G018082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge8 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (-15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F03AtanH2 = N3.frac (1213650817503009077687380326822445484002699435183631860422425910868947403813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce0c7f9d05f58da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F03AtanH3 = N3.frac (143303159884535938153187045720652449830345939147519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bef93edde0f1e37
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15036930653995889789089 : Int) * (143303159884535938153187045720652449830345939147519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2154839677682252542768968238479409493149381070234415511169437325367620191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH3) = N3.frac (-2154839677682252542768968238479409493149381070234415511169437325367620191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2154839677682252542768968238479409493149381070234415511169437325367620191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213650817503009077687380326822445484002699435183631860422425910868947403813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH3)) = N3.frac (1213650817503009077687380326822445484002699435183631860422425910868947403813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213650817503009077687380326822445484002699435183631860422425910868947403813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213650817503009077687380326822445484002699435183631860422425910868947403813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH3)) = q11EdgeS004G018082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F03AtanDown ^ 2) 2 3 q11EdgeS004G018082F03AtanH3 q11EdgeS004G018082F03AtanH2 q11EdgeS004G018082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_efcd9346bfea7ad1 : q11EdgeS004G018082F03AtanH1 = N3.frac (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanH1_exact : hsum (-q11EdgeS004G018082F03AtanDown ^ 2) 1 5 = q11EdgeS004G018082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge8 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (-15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F03AtanH1 = N3.frac (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efcd9346bfea7ad1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F03AtanH2 = N3.frac (1213650817503009077687380326822445484002699435183631860422425910868947403813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce0c7f9d05f58da7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15036930653995889789089 : Int) * (1213650817503009077687380326822445484002699435183631860422425910868947403813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18249583180958168576685391727666526196377745394273189469865080267227831509061473522591762684396357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH2) = N3.frac (-18249583180958168576685391727666526196377745394273189469865080267227831509061473522591762684396357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18249583180958168576685391727666526196377745394273189469865080267227831509061473522591762684396357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH2)) = N3.frac (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH2)) = q11EdgeS004G018082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F03AtanDown ^ 2) 1 4 q11EdgeS004G018082F03AtanH2 q11EdgeS004G018082F03AtanH1 q11EdgeS004G018082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_639e31bc606dad0e : q11EdgeS004G018082F03AtanH0 = N3.frac (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanH0_exact : hsum (-q11EdgeS004G018082F03AtanDown ^ 2) 0 6 = q11EdgeS004G018082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge8 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (-15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F03AtanH0 = N3.frac (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_639e31bc606dad0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F03AtanH1 = N3.frac (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efcd9346bfea7ad1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15036930653995889789089 : Int) * (2448815443307692976589564678898166166169745977927660759818967976767435951767578361753929447727348923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36822668005451982525746020915036885272151563608859567544838194424074903019552695441446314147166135148499412488303581301147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH1) = N3.frac (-36822668005451982525746020915036885272151563608859567544838194424074903019552695441446314147166135148499412488303581301147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36822668005451982525746020915036885272151563608859567544838194424074903019552695441446314147166135148499412488303581301147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH1)) = N3.frac (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F03AtanDown ^ 2)) * q11EdgeS004G018082F03AtanH1)) = q11EdgeS004G018082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F03AtanDown ^ 2) 0 5 q11EdgeS004G018082F03AtanH1 q11EdgeS004G018082F03AtanH0 q11EdgeS004G018082F03AtanH1_exact hBridge33
theorem q11EdgeS004G018082F03AtanP0_exact : (q11EdgeS004G018082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d1da64c24ffb365 : q11EdgeS004G018082F03AtanP1 = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanP1_exact : (q11EdgeS004G018082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G018082F03AtanP1 = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d1da64c24ffb365
  have hBridge2 : q11EdgeS004G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge10 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15036930653995889789089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03AtanP0 * (q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15036930653995889789089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15036930653995889789089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F03AtanP0 * (q11EdgeS004G018082F03AtanDown ^ 2)) = q11EdgeS004G018082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03AtanDown ^ 2) 0 q11EdgeS004G018082F03AtanP0 q11EdgeS004G018082F03AtanP1 q11EdgeS004G018082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b96e51cc18e83322 : q11EdgeS004G018082F03AtanP2 = N3.frac (226109283493081257803115974562245732903449921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanP2_exact : (q11EdgeS004G018082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G018082F03AtanP2 = N3.frac (226109283493081257803115974562245732903449921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b96e51cc18e83322
  have hBridge2 : q11EdgeS004G018082F03AtanP1 = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d1da64c24ffb365
  have hBridge3 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge10 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15036930653995889789089 : Int) * (15036930653995889789089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (226109283493081257803115974562245732903449921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03AtanP1 * (q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (226109283493081257803115974562245732903449921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226109283493081257803115974562245732903449921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (226109283493081257803115974562245732903449921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F03AtanP1 * (q11EdgeS004G018082F03AtanDown ^ 2)) = q11EdgeS004G018082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03AtanDown ^ 2) 1 q11EdgeS004G018082F03AtanP1 q11EdgeS004G018082F03AtanP2 q11EdgeS004G018082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4a5a5adcc815d12a : q11EdgeS004G018082F03AtanP3 = N3.frac (3399989616110160405528459639833285121008138398578735382425163711969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanP3_exact : (q11EdgeS004G018082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G018082F03AtanP3 = N3.frac (3399989616110160405528459639833285121008138398578735382425163711969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a5a5adcc815d12a
  have hBridge2 : q11EdgeS004G018082F03AtanP2 = N3.frac (226109283493081257803115974562245732903449921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b96e51cc18e83322
  have hBridge3 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge10 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226109283493081257803115974562245732903449921 : Int) * (15036930653995889789089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3399989616110160405528459639833285121008138398578735382425163711969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03AtanP2 * (q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (3399989616110160405528459639833285121008138398578735382425163711969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3399989616110160405528459639833285121008138398578735382425163711969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3399989616110160405528459639833285121008138398578735382425163711969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F03AtanP2 * (q11EdgeS004G018082F03AtanDown ^ 2)) = q11EdgeS004G018082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03AtanDown ^ 2) 2 q11EdgeS004G018082F03AtanP2 q11EdgeS004G018082F03AtanP3 q11EdgeS004G018082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ecdd4d1af7dc691c : q11EdgeS004G018082F03AtanP4 = N3.frac (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanP4_exact : (q11EdgeS004G018082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G018082F03AtanP4 = N3.frac (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ecdd4d1af7dc691c
  have hBridge2 : q11EdgeS004G018082F03AtanP3 = N3.frac (3399989616110160405528459639833285121008138398578735382425163711969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a5a5adcc815d12a
  have hBridge3 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge10 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3399989616110160405528459639833285121008138398578735382425163711969 : Int) * (15036930653995889789089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03AtanP3 * (q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F03AtanP3 * (q11EdgeS004G018082F03AtanDown ^ 2)) = q11EdgeS004G018082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03AtanDown ^ 2) 3 q11EdgeS004G018082F03AtanP3 q11EdgeS004G018082F03AtanP4 q11EdgeS004G018082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9080e8a4242d084 : q11EdgeS004G018082F03AtanP5 = N3.frac (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanP5_exact : (q11EdgeS004G018082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G018082F03AtanP5 = N3.frac (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9080e8a4242d084
  have hBridge2 : q11EdgeS004G018082F03AtanP4 = N3.frac (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ecdd4d1af7dc691c
  have hBridge3 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge10 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51125408081754588568330543144934161226076709770337714498777720696413657132196103754906241 : Int) * (15036930653995889789089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03AtanP4 * (q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F03AtanP4 * (q11EdgeS004G018082F03AtanDown ^ 2)) = q11EdgeS004G018082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03AtanDown ^ 2) 4 q11EdgeS004G018082F03AtanP4 q11EdgeS004G018082F03AtanP5 q11EdgeS004G018082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_446a28c81e35c9ec : q11EdgeS004G018082F03AtanP6 = N3.frac (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanP6_exact : (q11EdgeS004G018082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G018082F03AtanP6 = N3.frac (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_446a28c81e35c9ec
  have hBridge2 : q11EdgeS004G018082F03AtanP5 = N3.frac (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9080e8a4242d084
  have hBridge3 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122625163217 : Int) * (-122625163217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15036930653995889789089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F03AtanDown ^ 2) = (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanDown) := pow_two q11EdgeS004G018082F03AtanDown
  have hBridge10 : (q11EdgeS004G018082F03AtanDown ^ 2) = N3.frac (15036930653995889789089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (768769215982584774738160562530572185684682236657204425448749931493865069711595212959399992793766510298459804449 : Int) * (15036930653995889789089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F03AtanP5 * (q11EdgeS004G018082F03AtanDown ^ 2)) = N3.frac (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F03AtanP5 * (q11EdgeS004G018082F03AtanDown ^ 2)) = q11EdgeS004G018082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F03AtanDown ^ 2) 5 q11EdgeS004G018082F03AtanP5 q11EdgeS004G018082F03AtanP6 q11EdgeS004G018082F03AtanP5_exact hBridge19
def q11EdgeS004G018082F03AtanSeries : QI := ⟨((-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433 : Rat) / (45045 * 2 ^ 520)), ((-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G018082F03AtanShifted : QI := ⟨((1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G018082F03AtanPositive : QI := ⟨((21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G018082F03AtanValue : QI := ⟨((1579872447163 : Rat) / 1099511627776), ((789936223583 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_39da49d7d5593166 : q11EdgeS004G018082F03AtanSeries.lo = N3.frac (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_615ff3f1060683e6 : q11EdgeS004G018082F03AtanSeries.hi = N3.frac (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanSeries_exact : atser q11EdgeS004G018082F03AtanRatio = q11EdgeS004G018082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082F03AtanRatio q11EdgeS004G018082F03AtanDown q11EdgeS004G018082F03AtanUp q11EdgeS004G018082F03AtanH0 q11EdgeS004G018082F03AtanP6 q11EdgeS004G018082F03AtanSeries
    q11EdgeS004G018082F03AtanDown_exact q11EdgeS004G018082F03AtanUp_exact q11EdgeS004G018082F03AtanH0_exact q11EdgeS004G018082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F03AtanDown = N3.frac (-122625163217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082F03AtanUp = N3.frac (-7664072701) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G018082F03AtanH0 = N3.frac (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_639e31bc606dad0e
  have hBridge7 : q11EdgeS004G018082F03AtanP6 = N3.frac (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_446a28c81e35c9ec
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-122625163217 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122625163216 rfl
  have hBridge11 : q11EdgeS004G018082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-122625163217 : Int) * (8910673159565686280632013910075399259280279008544399904413396475989269107268802043950274834968511450776905078397266483246693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1092672750565083364995118371638410194945685115372055975870011941509516745819372731731465659070021455707051446692580983274769325200491381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanH0) = N3.frac (-1092672750565083364995118371638410194945685115372055975870011941509516745819372731731465659070021455707051446692580983274769325200491381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G018082F03AtanDown) = N3.frac (122625163217) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-122625163217) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (122625163217 : Int) * (11559929389656915925794358850762733446369595247071325416040089225064262741646396410249769434820445644375122662022598556291258793856961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1417538228183674507033379914452648733802136533278348720382436371038748266008161263106760868681474990230176154404916675307684171787096399576603537 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G018082F03AtanDown) * q11EdgeS004G018082F03AtanP6) = N3.frac (1417538228183674507033379914452648733802136533278348720382436371038748266008161263106760868681474990230176154404916675307684171787096399576603537) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1417538228183674507033379914452648733802136533278348720382436371038748266008161263106760868681474990230176154404916675307684171787096399576603537 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1417538228183674507033379914452648733802136533278348720382436371038748266008161263106760868681474990230176154404916675307684171787096399576603537 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G018082F03AtanDown) * q11EdgeS004G018082F03AtanP6) / (13 : Rat)) = N3.frac (1417538228183674507033379914452648733802136533278348720382436371038748266008161263106760868681474990230176154404916675307684171787096399576603537) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1092672750565083364995118371638410194945685115372055975870011941509516745819372731731465659070021455707051446692580983274769325200491381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1417538228183674507033379914452648733802136533278348720382436371038748266008161263106760868681474990230176154404916675307684171787096399576603537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanH0) - (((-q11EdgeS004G018082F03AtanDown) * q11EdgeS004G018082F03AtanP6) / (13 : Rat))) = N3.frac (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1092672750565083364995118371638410194945685115372055975870011941509516745819372731731465659070021455707051446692580983274769325200491381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1417538228183674507033379914452648733802136533278348720382436371038748266008161263106760868681474990230176154404916675307684171787096399576603537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17172483907112128949578014301711777335735767422197942858330082821891561858364508676913959717097825059144911868300518569305707447545288439893281981557576509842023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanH0) + (((-q11EdgeS004G018082F03AtanDown) * q11EdgeS004G018082F03AtanP6) / (13 : Rat))) = N3.frac (-17172483907112128949578014301711777335735767422197942858330082821891561858364508676913959717097825059144911868300518569305707447545288439893281981557576509842023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7664072701 : Int) * 1099511627776 - (-122625163217 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G018082F03AtanUp - q11EdgeS004G018082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17172483907112128949578014301711777335735767422197942858330082821891561858364508676913959717097825059144911868300518569305707447545288439893281981557576509842023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanH0) + (((-q11EdgeS004G018082F03AtanDown) * q11EdgeS004G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F03AtanUp - q11EdgeS004G018082F03AtanDown)) = N3.frac (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G018082F03AtanSeries.lo = N3.frac (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39da49d7d5593166
  have hBridge53 : q11EdgeS004G018082F03AtanSeries.hi = N3.frac (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_615ff3f1060683e6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanH0) - (((-q11EdgeS004G018082F03AtanDown) * q11EdgeS004G018082F03AtanP6) / (13 : Rat))) = q11EdgeS004G018082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G018082F03AtanDown * q11EdgeS004G018082F03AtanH0) + (((-q11EdgeS004G018082F03AtanDown) * q11EdgeS004G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F03AtanUp - q11EdgeS004G018082F03AtanDown)) = q11EdgeS004G018082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1629aa9d047b765c : q11EdgeS004G018082F03AtanShifted.lo = N3.frac (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80d842708a822910 : q11EdgeS004G018082F03AtanShifted.hi = N3.frac (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanShifted_exact : atanS q11EdgeS004G018082F03AtanReduced = q11EdgeS004G018082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082F03AtanReduced q11EdgeS004G018082F03AtanRatio q11EdgeS004G018082F03AtanIndex q11EdgeS004G018082F03AtanSeries q11EdgeS004G018082F03AtanShifted
    q11EdgeS004G018082F03AtanIndex_exact q11EdgeS004G018082F03AtanRatio_exact q11EdgeS004G018082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082F03AtanSeries.lo = N3.frac (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39da49d7d5593166
  have hBridge9 : q11EdgeS004G018082F03AtanSeries.hi = N3.frac (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_615ff3f1060683e6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17172483907121952489499327166045518658542924277923191664505701778523812142415807202397396274651154911964874489982813690055733520105170691203766559606642372353433 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G018082F03AtanSeries.lo) = N3.frac (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17172483906971509786129030431649193288519734245955497254993739196401111133118183806938823374739505870732416872459624165193343686216962985828808440745954668864103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G018082F03AtanSeries.hi) = N3.frac (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082F03AtanShifted.lo = N3.frac (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1629aa9d047b765c
  have hBridge21 : q11EdgeS004G018082F03AtanShifted.hi = N3.frac (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80d842708a822910
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G018082F03AtanSeries.lo) = q11EdgeS004G018082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G018082F03AtanSeries.hi) = q11EdgeS004G018082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_010a2b62e97dc5ab : q11EdgeS004G018082F03AtanPositive.lo = N3.frac (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8df9aa1c01215320 : q11EdgeS004G018082F03AtanPositive.hi = N3.frac (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F03AtanPositive_exact : atanP q11EdgeS004G018082F03AtanMagnitude = q11EdgeS004G018082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082F03AtanMagnitude q11EdgeS004G018082F03AtanReduced q11EdgeS004G018082F03AtanShifted q11EdgeS004G018082F03AtanPositive
    q11EdgeS004G018082F03AtanReduced_exact q11EdgeS004G018082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F03AtanMagnitude = N3.frac (7972480012586680473429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (7972480012586680473429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6898452041811680473428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082F03AtanShifted.lo = N3.frac (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1629aa9d047b765c
  have hBridge24 : q11EdgeS004G018082F03AtanShifted.hi = N3.frac (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80d842708a822910
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1974511761314661593809106801972093671185465758112393680326600826201670704528791533288806056712774853116337966491913783280837255097599050689850331525706344110118307000018473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F03AtanShifted.hi) = N3.frac (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1974511761300314259550119227871894097226634948189000834506759031690099182630159769641956835234522780009541862391039383591034880616890264619480584477315484533905672235883753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F03AtanShifted.lo) = N3.frac (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082F03AtanPositive.lo = N3.frac (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_010a2b62e97dc5ab
  have hBridge46 : q11EdgeS004G018082F03AtanPositive.hi = N3.frac (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df9aa1c01215320
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F03AtanShifted.hi) = q11EdgeS004G018082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F03AtanShifted.lo) = q11EdgeS004G018082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082F03AtanValue_exact : atanI q11EdgeS004G018082F03AtanArgument = q11EdgeS004G018082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082F03AtanArgument q11EdgeS004G018082F03AtanMagnitude q11EdgeS004G018082F03AtanPositive q11EdgeS004G018082F03AtanValue
    q11EdgeS004G018082F03AtanMagnitude_exact q11EdgeS004G018082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F03AtanArgument = N3.frac (7972480012586680473429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (7972480012586680473429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7972480012586680473429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F03AtanPositive.lo = N3.frac (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_010a2b62e97dc5ab
  have hBridge10 : q11EdgeS004G018082F03AtanPositive.hi = N3.frac (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8df9aa1c01215320
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1579872447163 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14584038874887292549323356699565926418326391194067785230457309151103017449587903950590583532831656774751932314795053735622212966556509304288699455364324982472957197164899991552 rfl
  have hInt13 : (21186861217145835336163861825893304785743967055819532877561181500470946449655910119319799890987112498370338859505939311129391960362133044717253440452908600033366612732127539127 : Int) * 1099511627776 < ((1579872447163 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 160949118380878504151056289793993962833472902333200113770176816486017236316952581881106598050378501134236753857540604238806165554431448720018897162019209527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G018082F03AtanPositive.lo) = N3.frac (1579872447163) 1099511627776 := root129_rdn_cert (1579872447163 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1579872447166 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 869123814758177549121695236262132716142805902467265941781178021744602499663169935377349603375999213287059749478578256728994273121789395420764496229583603613317128443444330495 rfl
  have hInt17 : (21186861217160182670496574339959845214970169930689725325286822615464522898275679312804594285894888854139493414261223887198625180186104802486928283161854163374622839258893979721 : Int) * 1099511627776 ≤ (1579872447166 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13875864178509993504352717753097787665017058193933719402446307945844432186241686597094340527506036062599109319174016083132024858989151357587953856296760588386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G018082F03AtanPositive.hi) = N3.frac (1579872447166) 1099511627776 := root129_rup_cert (1579872447166 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082F03AtanValue.lo = N3.frac (1579872447163) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082F03AtanValue.hi = N3.frac (789936223583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1579872447163 : Int) * 1099511627776 = (1579872447163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082F03AtanPositive.lo) = q11EdgeS004G018082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1579872447166 : Int) * 549755813888 = (789936223583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082F03AtanPositive.hi) = q11EdgeS004G018082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082F03 : EV := ⟨⟨((5678258056575 : Rat) / 1099511627776), ((709782257073 : Rat) / 137438953472)⟩, ⟨((3804602713039 : Rat) / 2199023255552), ((3804602713041 : Rat) / 2199023255552)⟩, ⟨((1579872447163 : Rat) / 1099511627776), ((789936223583 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G018082F03AtU_exact : edge q11EdgeS004G018082F03U q11EdgeS004G018082Y = q11EdgeS004G018082F03 := by
  refine q11Edge082_exact q11EdgeS004G018082F03U q11EdgeS004G018082Y q11EdgeS004G018082F03LogArgument q11EdgeS004G018082F03AtanArgument q11EdgeS004G018082F03LogValue q11EdgeS004G018082F03AtanValue q11EdgeS004G018082F03
    q11EdgeS004G018082F03LogArgument_exact q11EdgeS004G018082F03AtanArgument_exact q11EdgeS004G018082F03LogValue_exact q11EdgeS004G018082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F03U = N3.frac (7972480012586680473429) (1425974688813266605000) := rfl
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
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (7972480012586680473429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7972480012586680473429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082F03LogValue.lo = N3.frac (3804602713039) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082F03LogValue.hi = N3.frac (3804602713041) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3804602713039 : Int) * (2199023255552 : Int) = (3804602713039 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.lo) = N3.frac (3804602713039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3804602713041 : Int) * (2199023255552 : Int) = (3804602713041 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.hi) = N3.frac (3804602713041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082F03AtanValue.lo = N3.frac (1579872447163) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082F03AtanValue.hi = N3.frac (789936223583) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3804602713039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1605579457487 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.lo) - (1 : Rat)) = N3.frac (1605579457487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7972480012586680473429 : Int) * (1605579457487 : Int) * (3135751502528899645134822440960000 : Int) = (12800450133434873366090350138612923 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.lo) - (1 : Rat))) = N3.frac (12800450133434873366090350138612923) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (1579872447163 : Int) * (4899611722701405695523160064 : Int) = (5302584995343157173941640625 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.lo) = N3.frac (5302584995343157173941640625) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12800450133434873366090350138612923 : Int) * 4899611722701405695523160064 + (5302584995343157173941640625 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (16194104530454493957413000138612923 : Int) * 3135751502528899645134822440960000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.lo)) = N3.frac (16194104530454493957413000138612923) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3804602713041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1605579457489 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.hi) - (1 : Rat)) = N3.frac (1605579457489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7972480012586680473429 : Int) * (1605579457489 : Int) * (3135751502528899645134822440960000 : Int) = (12800450133450818326115523499559781 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.hi) - (1 : Rat))) = N3.frac (12800450133450818326115523499559781) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (188446604719284834443198464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (789936223583 : Int) * (188446604719284834443198464 : Int) = (203945576744354853314140625 : Int) * 285194937762653321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.hi) = N3.frac (203945576744354853314140625) (188446604719284834443198464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (188446604719284834443198464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12800450133450818326115523499559781 : Int) * 188446604719284834443198464 + (203945576744354853314140625 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (16194104530476883085262823499559781 : Int) * 3135751502528899645134822440960000 * 188446604719284834443198464 := rfl
  have hBridge77 : ((q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.hi)) = N3.frac (16194104530476883085262823499559781) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5678258056575 : Int) * 3135751502528899645134822440960000 ≤ (16194104530454493957413000138612923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2830919453059776846781321207349248 rfl
  have hInt80 : (16194104530454493957413000138612923 : Int) * 1099511627776 < ((5678258056575 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304832049469122798353501233610751 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.lo))) = N3.frac (5678258056575) 1099511627776 := root129_rdn_cert (5678258056575 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5678258056584 : Int)-1) * 3135751502528899645134822440960000 < (16194104530476883085262823499559781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362013839472838154453769892397055 rfl
  have hInt84 : (16194104530476883085262823499559781 : Int) * 1099511627776 ≤ (5678258056584 : Int) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773737663056061490681052548562944 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.hi))) = N3.frac (5678258056584) 1099511627776 := root129_rup_cert (5678258056584 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082F03.g.lo = N3.frac (5678258056575) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5678258056575 : Int) * 1099511627776 = (5678258056575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.lo))) = q11EdgeS004G018082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082F03.g.hi = N3.frac (709782257073) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5678258056584 : Int) * 137438953472 = (709782257073 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F03AtanValue.hi))) = q11EdgeS004G018082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082F03.l.lo = N3.frac (3804602713039) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3804602713039 : Int) * 2199023255552 = (3804602713039 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.lo) = q11EdgeS004G018082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082F03.l.hi = N3.frac (3804602713041) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3804602713041 : Int) * 2199023255552 = (3804602713041 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F03LogValue.hi) = q11EdgeS004G018082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082F03.a.lo = N3.frac (1579872447163) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1579872447163 : Int) * 1099511627776 = (1579872447163 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082F03AtanValue.lo = q11EdgeS004G018082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082F03.a.hi = N3.frac (789936223583) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (789936223583 : Int) * 549755813888 = (789936223583 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G018082F03AtanValue.hi = q11EdgeS004G018082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082F03_exact : edge (q11EdgeS004G018082X + frequencyEdge 3) q11EdgeS004G018082Y = q11EdgeS004G018082F03 := by
  rw [q11EdgeS004G018082F03U_exact]
  exact q11EdgeS004G018082F03AtU_exact

end Li2Lean.P0.Q11Data
end
