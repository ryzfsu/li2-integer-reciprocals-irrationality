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
def q11EdgeS004G018082F01U : Rat := ((5120530634960147263429 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082F01LogArgument : Rat := ((27373370065572433162101432535442197520838041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082F01AtanArgument : Rat := ((5120530634960147263429 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082F01U_exact : q11EdgeS004G018082X + frequencyEdge 1 = q11EdgeS004G018082F01U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 2 + (3 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (5120530634960147263429 : Int) * 1425974688813266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G018082X + frequencyEdge 1) = N3.frac (5120530634960147263429) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082F01U = N3.frac (5120530634960147263429) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5120530634960147263429 : Int) * 1425974688813266605000 = (5120530634960147263429 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X + frequencyEdge 1) = q11EdgeS004G018082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082F01LogArgument_exact : q11EdgeS004G018082F01U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082F01LogArgument := by
  have hBridge1 : q11EdgeS004G018082F01U = N3.frac (5120530634960147263429) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5120530634960147263429 : Int) * (5120530634960147263429 : Int) * (2033403813136092531312791050808226025000000 : Int) = (26219833983565368908000807535442197520838041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082F01U * q11EdgeS004G018082F01U) = N3.frac (26219833983565368908000807535442197520838041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01U ^ 2) = (q11EdgeS004G018082F01U * q11EdgeS004G018082F01U) := pow_two q11EdgeS004G018082F01U
  have hBridge8 : (q11EdgeS004G018082F01U ^ 2) = N3.frac (26219833983565368908000807535442197520838041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((26219833983565368908000807535442197520838041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (27373370065572433162101432535442197520838041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082F01U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (27373370065572433162101432535442197520838041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082F01LogArgument = N3.frac (27373370065572433162101432535442197520838041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27373370065572433162101432535442197520838041 : Int) * 2033403813136092531312791050808226025000000 = (27373370065572433162101432535442197520838041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082F01U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082F01AtanArgument_exact : q11EdgeS004G018082F01U / q11EdgeS004G018082Y = q11EdgeS004G018082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G018082F01U = N3.frac (5120530634960147263429) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5120530634960147263429 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (5120530634960147263429 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082F01U / q11EdgeS004G018082Y) = N3.frac (5120530634960147263429) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082F01AtanArgument = N3.frac (5120530634960147263429) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5120530634960147263429 : Int) * 1074027970775000000000 = (5120530634960147263429 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082F01U / q11EdgeS004G018082Y) = q11EdgeS004G018082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082F01LogK : Int := 4
def q11EdgeS004G018082F01LogDown : Rat := ((925091049429 : Rat) / 1099511627776)
def q11EdgeS004G018082F01LogUp : Rat := ((462545524715 : Rat) / 549755813888)
def q11EdgeS004G018082F01LogY : Rat := ((-174420578347 : Rat) / 2024602677205)
theorem q11EdgeS004G018082F01LogK_exact : logRed q11EdgeS004G018082F01LogArgument = q11EdgeS004G018082F01LogK := by
  have hBridge1 : q11EdgeS004G018082F01LogArgument = N3.frac (27373370065572433162101432535442197520838041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-380605158606437197795210738058028853100439 : Int) * 27373370065572433162101432535442197520838041 + (5123648233614582025579287463016160665078017 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082F01LogArgument.num = (27373370065572433162101432535442197520838041 : Int) ∧ q11EdgeS004G018082F01LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (-380605158606437197795210738058028853100439) (5123648233614582025579287463016160665078017) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 27373370065572433162101432535442197520838041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (27373370065572433162101432535442197520838041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 27373370065572433162101432535442197520838041 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (27373370065572433162101432535442197520838041 : Int) * 1 * (32534461010177480501004656812931616400000000 : Int) = (27373370065572433162101432535442197520838041 : Int) * 2033403813136092531312791050808226025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082F01LogArgument / pow2z (4 : Int)) = N3.frac (27373370065572433162101432535442197520838041) (32534461010177480501004656812931616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32534461010177480501004656812931616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32534461010177480501004656812931616399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (27373370065572433162101432535442197520838041 : Int) * 3 ≤ (4 : Int) * 32534461010177480501004656812931616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48017733843992622517714329645399873037485877 rfl
  have hBridge42 : (q11EdgeS004G018082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (32534461010177480501004656812931616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32534461010177480501004656812931616399999999 rfl
  have hInt45 : (2 : Int) * 32534461010177480501004656812931616400000000 ≤ (27373370065572433162101432535442197520838041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17051188176362338484294983980463359762514123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G018082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27373370065572433162101432535442197520838041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G018082F01LogDown_exact : rdn (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK) = q11EdgeS004G018082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogArgument = N3.frac (27373370065572433162101432535442197520838041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32534461010177480501004656812931616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27373370065572433162101432535442197520838041 : Int) * 1 * (32534461010177480501004656812931616400000000 : Int) = (27373370065572433162101432535442197520838041 : Int) * 2033403813136092531312791050808226025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK) = N3.frac (27373370065572433162101432535442197520838041) (32534461010177480501004656812931616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32534461010177480501004656812931616400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (925091049429 : Int) * 32534461010177480501004656812931616400000000 ≤ (27373370065572433162101432535442197520838041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408957077526299974593854605879103973026816 rfl
  have hInt18 : (27373370065572433162101432535442197520838041 : Int) * 1099511627776 < ((925091049429 : Int)+1) * 32534461010177480501004656812931616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32125503932651180526410802207052512426973183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK)) = N3.frac (925091049429) 1099511627776 := root129_rdn_cert (925091049429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F01LogDown = N3.frac (925091049429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (925091049429 : Int) * 1099511627776 = (925091049429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK)) = q11EdgeS004G018082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F01LogUp_exact : rup (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK) = q11EdgeS004G018082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogArgument = N3.frac (27373370065572433162101432535442197520838041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32534461010177480501004656812931616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27373370065572433162101432535442197520838041 : Int) * 1 * (32534461010177480501004656812931616400000000 : Int) = (27373370065572433162101432535442197520838041 : Int) * 2033403813136092531312791050808226025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK) = N3.frac (27373370065572433162101432535442197520838041) (32534461010177480501004656812931616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32534461010177480501004656812931616400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((925091049430 : Int)-1) * 32534461010177480501004656812931616400000000 < (27373370065572433162101432535442197520838041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408957077526299974593854605879103973026815 rfl
  have hInt18 : (27373370065572433162101432535442197520838041 : Int) * 1099511627776 ≤ (925091049430 : Int) * 32534461010177480501004656812931616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32125503932651180526410802207052512426973184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK)) = N3.frac (925091049430) 1099511627776 := root129_rup_cert (925091049430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F01LogUp = N3.frac (462545524715) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (925091049430 : Int) * 549755813888 = (462545524715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082F01LogArgument / pow2z q11EdgeS004G018082F01LogK)) = q11EdgeS004G018082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F01LogY_exact : logCoordinate q11EdgeS004G018082F01LogDown = q11EdgeS004G018082F01LogY := by
  have hBridge1 : q11EdgeS004G018082F01LogDown = N3.frac (925091049429) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((925091049429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-174420578347 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082F01LogDown - (1 : Rat)) = N3.frac (-174420578347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((925091049429 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2024602677205 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082F01LogDown + (1 : Rat)) = N3.frac (2024602677205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174420578347 : Int) * 1099511627776 * (2024602677205 : Int) = (-174420578347 : Int) * 1099511627776 * (2024602677205 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082F01LogDown - (1 : Rat)) / (q11EdgeS004G018082F01LogDown + (1 : Rat))) = N3.frac (-174420578347) (2024602677205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082F01LogDown = ((q11EdgeS004G018082F01LogDown - (1 : Rat)) / (q11EdgeS004G018082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082F01LogDown = N3.frac (-174420578347) (2024602677205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt23 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174420578347 : Int) * 2024602677205 = (-174420578347 : Int) * 2024602677205 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082F01LogDown = q11EdgeS004G018082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082F01LogH0 : Rat := ((803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012 : Rat) / 801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125)
def q11EdgeS004G018082F01LogH1 : Rat := ((65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743 : Rat) / 195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125)
def q11EdgeS004G018082F01LogH2 : Rat := ((9596472968589796782943265023581153997460725428544489864306660381977915529952 : Rat) / 47727872449557391256732295818066429179645645740597799534213824079632378328125)
def q11EdgeS004G018082F01LogH3 : Rat := ((1673051683782981700774011205444109284616362295171903 : Rat) / 11643738995701393987032929746363997074861623098233125)
def q11EdgeS004G018082F01LogH4 : Rat := ((45362978849360305380003956 : Rat) / 405802584054019689234590475)
def q11EdgeS004G018082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F01LogP1 : Rat := ((30422538150901965252409 : Rat) / 4099016000545653426612025)
def q11EdgeS004G018082F01LogP2 : Rat := ((925530827543085567103587905123253231080303281 : Rat) / 16801932172729284252572770196773444552469874600625)
def q11EdgeS004G018082F01LogP3 : Rat := ((28156996910765388080400497868346024446545306924619240702595435853929 : Rat) / 68871388816100131683596386461856319162547829351511976239846787993697515625)
def q11EdgeS004G018082F01LogP4 : Rat := ((856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961 : Rat) / 282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625)
def q11EdgeS004G018082F01LogP5 : Rat := ((26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049 : Rat) / 1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625)
def q11EdgeS004G018082F01LogP6 : Rat := ((792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041 : Rat) / 4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625)
theorem q11EdgeS004G018082F01LogH6_exact : hsum (q11EdgeS004G018082F01LogY ^ 2) 6 0 = q11EdgeS004G018082F01LogH6 := by
  have hBridge1 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt2 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge6 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge8 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082F01LogH5_exact : hsum (q11EdgeS004G018082F01LogY ^ 2) 5 1 = q11EdgeS004G018082F01LogH5 := by
  have hBridge1 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt2 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge6 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge8 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30422538150901965252409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4099016000545653426612025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH6)) = q11EdgeS004G018082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 5 0 q11EdgeS004G018082F01LogH6 q11EdgeS004G018082F01LogH5 q11EdgeS004G018082F01LogH6_exact hBridge32
theorem q11EdgeS004G018082F01LogH4_exact : hsum (q11EdgeS004G018082F01LogY ^ 2) 4 2 = q11EdgeS004G018082F01LogH4 := by
  have hBridge1 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt2 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge6 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge8 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogH4 = N3.frac (45362978849360305380003956) (405802584054019689234590475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45089176006002187692732275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30422538150901965252409 : Int) * (1 : Int) * (45089176006002187692732275 : Int) = (30422538150901965252409 : Int) * 4099016000545653426612025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH5) = N3.frac (30422538150901965252409) (45089176006002187692732275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45089176006002187692732275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (405802584054019689234590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45089176006002187692732275 + (30422538150901965252409 : Int) * 9) * (405802584054019689234590475 : Int) = (45362978849360305380003956 : Int) * 9 * 45089176006002187692732275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH5)) = N3.frac (45362978849360305380003956) (405802584054019689234590475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405802584054019689234590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (405802584054019689234590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45362978849360305380003956 : Int) * 405802584054019689234590475 = (45362978849360305380003956 : Int) * 405802584054019689234590475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH5)) = q11EdgeS004G018082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 4 1 q11EdgeS004G018082F01LogH5 q11EdgeS004G018082F01LogH4 q11EdgeS004G018082F01LogH5_exact hBridge32
theorem q11EdgeS004G018082F01LogH3_exact : hsum (q11EdgeS004G018082F01LogY ^ 2) 3 3 = q11EdgeS004G018082F01LogH3 := by
  have hBridge1 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt2 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge6 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge8 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogH3 = N3.frac (1673051683782981700774011205444109284616362295171903) (11643738995701393987032929746363997074861623098233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F01LogH4 = N3.frac (45362978849360305380003956) (405802584054019689234590475) := rfl
  have hInt19 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405802584054019689234590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1663391285100199141004704249480571010694517585461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30422538150901965252409 : Int) * (45362978849360305380003956 : Int) * (1663391285100199141004704249480571010694517585461875 : Int) = (1380056954683222824186707994791181988834958530004 : Int) * 4099016000545653426612025 * 405802584054019689234590475 := rfl
  have hBridge23 : ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH4) = N3.frac (1380056954683222824186707994791181988834958530004) (1663391285100199141004704249480571010694517585461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1663391285100199141004704249480571010694517585461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11643738995701393987032929746363997074861623098233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1663391285100199141004704249480571010694517585461875 + (1380056954683222824186707994791181988834958530004 : Int) * 7) * (11643738995701393987032929746363997074861623098233125 : Int) = (1673051683782981700774011205444109284616362295171903 : Int) * 7 * 1663391285100199141004704249480571010694517585461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH4)) = N3.frac (1673051683782981700774011205444109284616362295171903) (11643738995701393987032929746363997074861623098233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11643738995701393987032929746363997074861623098233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11643738995701393987032929746363997074861623098233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1673051683782981700774011205444109284616362295171903 : Int) * 11643738995701393987032929746363997074861623098233125 = (1673051683782981700774011205444109284616362295171903 : Int) * 11643738995701393987032929746363997074861623098233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH4)) = q11EdgeS004G018082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 3 2 q11EdgeS004G018082F01LogH4 q11EdgeS004G018082F01LogH3 q11EdgeS004G018082F01LogH4_exact hBridge32
theorem q11EdgeS004G018082F01LogH2_exact : hsum (q11EdgeS004G018082F01LogY ^ 2) 2 4 = q11EdgeS004G018082F01LogH2 := by
  have hBridge1 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt2 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge6 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge8 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogH2 = N3.frac (9596472968589796782943265023581153997460725428544489864306660381977915529952) (47727872449557391256732295818066429179645645740597799534213824079632378328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F01LogH3 = N3.frac (1673051683782981700774011205444109284616362295171903) (11643738995701393987032929746363997074861623098233125) := rfl
  have hInt19 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11643738995701393987032929746363997074861623098233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30422538150901965252409 : Int) * (1673051683782981700774011205444109284616362295171903 : Int) * (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) = (50898478678318531596805859967868161531596280424929957463895566051439864327 : Int) * 4099016000545653426612025 * 11643738995701393987032929746363997074861623098233125 := rfl
  have hBridge23 : ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH3) = N3.frac (50898478678318531596805859967868161531596280424929957463895566051439864327) (47727872449557391256732295818066429179645645740597799534213824079632378328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47727872449557391256732295818066429179645645740597799534213824079632378328125 + (50898478678318531596805859967868161531596280424929957463895566051439864327 : Int) * 5) * (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) = (9596472968589796782943265023581153997460725428544489864306660381977915529952 : Int) * 5 * 47727872449557391256732295818066429179645645740597799534213824079632378328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH3)) = N3.frac (9596472968589796782943265023581153997460725428544489864306660381977915529952) (47727872449557391256732295818066429179645645740597799534213824079632378328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9596472968589796782943265023581153997460725428544489864306660381977915529952 : Int) * 47727872449557391256732295818066429179645645740597799534213824079632378328125 = (9596472968589796782943265023581153997460725428544489864306660381977915529952 : Int) * 47727872449557391256732295818066429179645645740597799534213824079632378328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH3)) = q11EdgeS004G018082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 2 3 q11EdgeS004G018082F01LogH3 q11EdgeS004G018082F01LogH2 q11EdgeS004G018082F01LogH3_exact hBridge32
theorem q11EdgeS004G018082F01LogH1_exact : hsum (q11EdgeS004G018082F01LogY ^ 2) 1 5 = q11EdgeS004G018082F01LogH1 := by
  have hBridge1 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt2 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge6 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge8 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogH1 = N3.frac (65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743) (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F01LogH2 = N3.frac (9596472968589796782943265023581153997460725428544489864306660381977915529952) (47727872449557391256732295818066429179645645740597799534213824079632378328125) := rfl
  have hInt19 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47727872449557391256732295818066429179645645740597799534213824079632378328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30422538150901965252409 : Int) * (9596472968589796782943265023581153997460725428544489864306660381977915529952 : Int) * (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) = (291949065001022529493188991049567745331694879378985004425379074263762206758652738604436836679654368 : Int) * 4099016000545653426612025 * 47727872449557391256732295818066429179645645740597799534213824079632378328125 := rfl
  have hBridge23 : ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH2) = N3.frac (291949065001022529493188991049567745331694879378985004425379074263762206758652738604436836679654368) (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 + (291949065001022529493188991049567745331694879378985004425379074263762206758652738604436836679654368 : Int) * 3) * (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) = (65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743 : Int) * 3 * 195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH2)) = N3.frac (65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743) (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743 : Int) * 195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 = (65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743 : Int) * 195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH2)) = q11EdgeS004G018082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 1 4 q11EdgeS004G018082F01LogH2 q11EdgeS004G018082F01LogH1 q11EdgeS004G018082F01LogH2_exact hBridge32
theorem q11EdgeS004G018082F01LogH0_exact : hsum (q11EdgeS004G018082F01LogY ^ 2) 0 6 = q11EdgeS004G018082F01LogH0 := by
  have hBridge1 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt2 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge6 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge8 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F01LogH0 = N3.frac (803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012) (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F01LogH1 = N3.frac (65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743) (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125) := rfl
  have hInt19 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30422538150901965252409 : Int) * (65504386679246961471696003035644956889368154661563769083941090828228008363617834317806625087519888743 : Int) * (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) = (1992809702800825179309295520480289094309269948351350974721832303026827998038052106979745199030695299087990353615887592731887 : Int) * 4099016000545653426612025 * 195637312842737816826608442133786167432109379346554352238547135261892738470577544737606564752520703125 := rfl
  have hBridge23 : ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH1) = N3.frac (1992809702800825179309295520480289094309269948351350974721832303026827998038052106979745199030695299087990353615887592731887) (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 + (1992809702800825179309295520480289094309269948351350974721832303026827998038052106979745199030695299087990353615887592731887 : Int) * 1) * (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) = (803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012 : Int) * 1 * 801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH1)) = N3.frac (803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012) (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012 : Int) * 801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 = (803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012 : Int) * 801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F01LogY ^ 2) * q11EdgeS004G018082F01LogH1)) = q11EdgeS004G018082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 0 5 q11EdgeS004G018082F01LogH1 q11EdgeS004G018082F01LogH0 q11EdgeS004G018082F01LogH1_exact hBridge32
theorem q11EdgeS004G018082F01LogP0_exact : (q11EdgeS004G018082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F01LogP0 := by
  have hBridge1 : q11EdgeS004G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082F01LogP1_exact : (q11EdgeS004G018082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F01LogP1 := by
  have hBridge1 : q11EdgeS004G018082F01LogP1 = N3.frac (30422538150901965252409) (4099016000545653426612025) := rfl
  have hBridge2 : q11EdgeS004G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt4 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge8 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge10 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30422538150901965252409 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 1 * 4099016000545653426612025 := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogP0 * (q11EdgeS004G018082F01LogY ^ 2)) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30422538150901965252409 : Int) * 4099016000545653426612025 = (30422538150901965252409 : Int) * 4099016000545653426612025 := rfl
  have hBridge19 : (q11EdgeS004G018082F01LogP0 * (q11EdgeS004G018082F01LogY ^ 2)) = q11EdgeS004G018082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 0 q11EdgeS004G018082F01LogP0 q11EdgeS004G018082F01LogP1 q11EdgeS004G018082F01LogP0_exact hBridge19
theorem q11EdgeS004G018082F01LogP2_exact : (q11EdgeS004G018082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F01LogP2 := by
  have hBridge1 : q11EdgeS004G018082F01LogP2 = N3.frac (925530827543085567103587905123253231080303281) (16801932172729284252572770196773444552469874600625) := rfl
  have hBridge2 : q11EdgeS004G018082F01LogP1 = N3.frac (30422538150901965252409) (4099016000545653426612025) := rfl
  have hBridge3 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt4 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge8 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge10 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge9.trans hBridge8
  have hInt11 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16801932172729284252572770196773444552469874600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30422538150901965252409 : Int) * (30422538150901965252409 : Int) * (16801932172729284252572770196773444552469874600625 : Int) = (925530827543085567103587905123253231080303281 : Int) * 4099016000545653426612025 * 4099016000545653426612025 := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogP1 * (q11EdgeS004G018082F01LogY ^ 2)) = N3.frac (925530827543085567103587905123253231080303281) (16801932172729284252572770196773444552469874600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16801932172729284252572770196773444552469874600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16801932172729284252572770196773444552469874600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (925530827543085567103587905123253231080303281 : Int) * 16801932172729284252572770196773444552469874600625 = (925530827543085567103587905123253231080303281 : Int) * 16801932172729284252572770196773444552469874600625 := rfl
  have hBridge19 : (q11EdgeS004G018082F01LogP1 * (q11EdgeS004G018082F01LogY ^ 2)) = q11EdgeS004G018082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 1 q11EdgeS004G018082F01LogP1 q11EdgeS004G018082F01LogP2 q11EdgeS004G018082F01LogP1_exact hBridge19
theorem q11EdgeS004G018082F01LogP3_exact : (q11EdgeS004G018082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F01LogP3 := by
  have hBridge1 : q11EdgeS004G018082F01LogP3 = N3.frac (28156996910765388080400497868346024446545306924619240702595435853929) (68871388816100131683596386461856319162547829351511976239846787993697515625) := rfl
  have hBridge2 : q11EdgeS004G018082F01LogP2 = N3.frac (925530827543085567103587905123253231080303281) (16801932172729284252572770196773444552469874600625) := rfl
  have hBridge3 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt4 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge8 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge10 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge9.trans hBridge8
  have hInt11 : (16801932172729284252572770196773444552469874600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68871388816100131683596386461856319162547829351511976239846787993697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (925530827543085567103587905123253231080303281 : Int) * (30422538150901965252409 : Int) * (68871388816100131683596386461856319162547829351511976239846787993697515625 : Int) = (28156996910765388080400497868346024446545306924619240702595435853929 : Int) * 16801932172729284252572770196773444552469874600625 * 4099016000545653426612025 := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogP2 * (q11EdgeS004G018082F01LogY ^ 2)) = N3.frac (28156996910765388080400497868346024446545306924619240702595435853929) (68871388816100131683596386461856319162547829351511976239846787993697515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68871388816100131683596386461856319162547829351511976239846787993697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68871388816100131683596386461856319162547829351511976239846787993697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28156996910765388080400497868346024446545306924619240702595435853929 : Int) * 68871388816100131683596386461856319162547829351511976239846787993697515625 = (28156996910765388080400497868346024446545306924619240702595435853929 : Int) * 68871388816100131683596386461856319162547829351511976239846787993697515625 := rfl
  have hBridge19 : (q11EdgeS004G018082F01LogP2 * (q11EdgeS004G018082F01LogY ^ 2)) = q11EdgeS004G018082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 2 q11EdgeS004G018082F01LogP2 q11EdgeS004G018082F01LogP3 q11EdgeS004G018082F01LogP2_exact hBridge19
theorem q11EdgeS004G018082F01LogP4_exact : (q11EdgeS004G018082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F01LogP4 := by
  have hBridge1 : q11EdgeS004G018082F01LogP4 = N3.frac (856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961) (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625) := rfl
  have hBridge2 : q11EdgeS004G018082F01LogP3 = N3.frac (28156996910765388080400497868346024446545306924619240702595435853929) (68871388816100131683596386461856319162547829351511976239846787993697515625) := rfl
  have hBridge3 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt4 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge8 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge10 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge9.trans hBridge8
  have hInt11 : (68871388816100131683596386461856319162547829351511976239846787993697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28156996910765388080400497868346024446545306924619240702595435853929 : Int) * (30422538150901965252409 : Int) * (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 : Int) = (856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961 : Int) * 68871388816100131683596386461856319162547829351511976239846787993697515625 * 4099016000545653426612025 := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogP3 * (q11EdgeS004G018082F01LogY ^ 2)) = N3.frac (856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961) (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961 : Int) * 282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 = (856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961 : Int) * 282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 := rfl
  have hBridge19 : (q11EdgeS004G018082F01LogP3 * (q11EdgeS004G018082F01LogY ^ 2)) = q11EdgeS004G018082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 3 q11EdgeS004G018082F01LogP3 q11EdgeS004G018082F01LogP4 q11EdgeS004G018082F01LogP3_exact hBridge19
theorem q11EdgeS004G018082F01LogP5_exact : (q11EdgeS004G018082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F01LogP5 := by
  have hBridge1 : q11EdgeS004G018082F01LogP5 = N3.frac (26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049) (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625) := rfl
  have hBridge2 : q11EdgeS004G018082F01LogP4 = N3.frac (856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961) (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625) := rfl
  have hBridge3 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt4 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge8 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge10 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge9.trans hBridge8
  have hInt11 : (282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (856607312732588797401237350188069881171489224008967946787061020258567248692750438939364961 : Int) * (30422538150901965252409 : Int) * (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 : Int) = (26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049 : Int) * 282304924736995406676202658201711641316175150572228502508726024908936130549173946230312503250390625 * 4099016000545653426612025 := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogP4 * (q11EdgeS004G018082F01LogY ^ 2)) = N3.frac (26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049) (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049 : Int) * 1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 = (26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049 : Int) * 1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 := rfl
  have hBridge19 : (q11EdgeS004G018082F01LogP4 * (q11EdgeS004G018082F01LogY ^ 2)) = q11EdgeS004G018082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 4 q11EdgeS004G018082F01LogP4 q11EdgeS004G018082F01LogP5 q11EdgeS004G018082F01LogP4_exact hBridge19
theorem q11EdgeS004G018082F01LogP6_exact : (q11EdgeS004G018082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F01LogP6 := by
  have hBridge1 : q11EdgeS004G018082F01LogP6 = N3.frac (792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041) (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625) := rfl
  have hBridge2 : q11EdgeS004G018082F01LogP5 = N3.frac (26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049) (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625) := rfl
  have hBridge3 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hInt4 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge8 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge10 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge9.trans hBridge8
  have hInt11 : (1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26060168651948793468246008797469478444616898383718096217804206132197566961408541527973933387742152009294535441049 : Int) * (30422538150901965252409 : Int) * (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 : Int) = (792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041 : Int) * 1157172403529780613424452879372640112030336889032130474841642555095831841733978175425422296353271165015818790171351572265625 * 4099016000545653426612025 := rfl
  have hBridge15 : (q11EdgeS004G018082F01LogP5 * (q11EdgeS004G018082F01LogY ^ 2)) = N3.frac (792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041) (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041 : Int) * 4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 = (792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041 : Int) * 4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 := rfl
  have hBridge19 : (q11EdgeS004G018082F01LogP5 * (q11EdgeS004G018082F01LogY ^ 2)) = q11EdgeS004G018082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01LogY ^ 2) 5 q11EdgeS004G018082F01LogP5 q11EdgeS004G018082F01LogP6 q11EdgeS004G018082F01LogP5_exact hBridge19
def q11EdgeS004G018082F01LogPositive : QI := ⟨((357321969029 : Rat) / 137438953472), ((1429287876117 : Rat) / 549755813888)⟩
theorem q11EdgeS004G018082F01LogPositive_exact : logPos q11EdgeS004G018082F01LogArgument q11EdgeS004G018082F01LogK = q11EdgeS004G018082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082F01LogArgument q11EdgeS004G018082F01LogK q11EdgeS004G018082F01LogDown q11EdgeS004G018082F01LogUp q11EdgeS004G018082F01LogY q11EdgeS004G018082F01LogH0 q11EdgeS004G018082F01LogP6 q11EdgeS004G018082F01LogPositive
    q11EdgeS004G018082F01LogDown_exact q11EdgeS004G018082F01LogUp_exact q11EdgeS004G018082F01LogY_exact q11EdgeS004G018082F01LogH0_exact q11EdgeS004G018082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F01LogDown = N3.frac (925091049429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082F01LogUp = N3.frac (462545524715) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082F01LogY = N3.frac (-174420578347) (2024602677205) := rfl
  have hBridge7 : q11EdgeS004G018082F01LogH0 = N3.frac (803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012) (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125) := rfl
  have hBridge8 : q11EdgeS004G018082F01LogP6 = N3.frac (792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041) (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (925091049429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925091049428 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2024602677205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024602677204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174420578347 : Int) * 1 < (0 : Int) * 2024602677205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174420578346 rfl
  have hBridge16 : q11EdgeS004G018082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082F01LogY) = N3.frac (174420578347) (2024602677205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174420578347) (2024602677205))
  have hInt18 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174420578347 : Int) * (803913285348938790282455140925719886731332734047617770039980122984438294319684927676797396571847612655050411942362527172810012 : Int) * (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 : Int) = (-140219020171398745503768369167347451610998386878678229687967782363329914976173649992205869002805575737645129061427467619022025106192010164 : Int) * 2024602677205 * 801920475646137965103145845405239597637023464099266419065258290681411466321646875569817651372816917355962421588746639580078125 := rfl
  have hBridge22 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0) = N3.frac (-140219020171398745503768369167347451610998386878678229687967782363329914976173649992205869002805575737645129061427467619022025106192010164) (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140219020171398745503768369167347451610998386878678229687967782363329914976173649992205869002805575737645129061427467619022025106192010164 : Int) * (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 : Int) = (-280438040342797491007536738334694903221996773757356459375935564726659829952347299984411738005611151475290258122854935238044050212384020328 : Int) * 1 * 1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) = N3.frac (-280438040342797491007536738334694903221996773757356459375935564726659829952347299984411738005611151475290258122854935238044050212384020328) (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9603233491275696853428957582145964075878531235747105596761156649627428345988604173369442116121045884246147133260486525338798302487810182180445893903223876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174420578347 : Int) * (792816475032851607730161118996580353293476645899109586509496167078237143244400376476848815015591929228309561645512470692460157424737041 : Int) * (9603233491275696853428957582145964075878531235747105596761156649627428345988604173369442116121045884246147133260486525338798302487810182180445893903223876953125 : Int) = (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227 : Int) * 2024602677205 * 4743268197458442298083544868808270067190489974825344534463421051804934974097434972264174254476148834055175272436516488162932732511846309297119140625 := rfl
  have hBridge32 : ((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) = N3.frac (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227) (9603233491275696853428957582145964075878531235747105596761156649627428345988604173369442116121045884246147133260486525338798302487810182180445893903223876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2024602677205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174420578347 : Int) * (-174420578347 : Int) * (4099016000545653426612025 : Int) = (30422538150901965252409 : Int) * 2024602677205 * 2024602677205 := rfl
  have hBridge37 : (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) = N3.frac (30422538150901965252409) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082F01LogY ^ 2) = (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogY) := pow_two q11EdgeS004G018082F01LogY
  have hBridge39 : (q11EdgeS004G018082F01LogY ^ 2) = N3.frac (30422538150901965252409) (4099016000545653426612025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4099016000545653426612025 - (30422538150901965252409 : Int) * 1) * (4099016000545653426612025 : Int) = (4068593462394751461359616 : Int) * 1 * 4099016000545653426612025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2)) = N3.frac (4068593462394751461359616) (4099016000545653426612025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9603233491275696853428957582145964075878531235747105596761156649627428345988604173369442116121045884246147133260486525338798302487810182180445893903223876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4099016000545653426612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9531959132448733683612672165762561399304587179868116871156976065054433913985957215919404114581098115176246394779695836279902678421455973452545733427200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4068593462394751461359616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227 : Int) * 4099016000545653426612025 * (9531959132448733683612672165762561399304587179868116871156976065054433913985957215919404114581098115176246394779695836279902678421455973452545733427200000000000 : Int) = (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227 : Int) * 9603233491275696853428957582145964075878531235747105596761156649627428345988604173369442116121045884246147133260486525338798302487810182180445893903223876953125 * (4068593462394751461359616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))) = N3.frac (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227) (9531959132448733683612672165762561399304587179868116871156976065054433913985957215919404114581098115176246394779695836279902678421455973452545733427200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9531959132448733683612672165762561399304587179868116871156976065054433913985957215919404114581098115176246394779695836279902678421455973452545733427200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227 : Int) * (4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 : Int) = (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227 : Int) * 1 * 9531959132448733683612672165762561399304587179868116871156976065054433913985957215919404114581098115176246394779695836279902678421455973452545733427200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2)))) = N3.frac (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227) (4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G018082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G018082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((462545524715 : Int) * 1099511627776 - (925091049429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G018082F01LogUp - q11EdgeS004G018082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (925091049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (925091049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (925091049429 : Int) = (1 : Int) * 1099511627776 * (925091049429 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082F01LogUp - q11EdgeS004G018082F01LogDown) / q11EdgeS004G018082F01LogDown) = N3.frac (1) (925091049429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (73396085319855249363817575676371722774645321284984499907908715700919141137691870562579411682274455486857097239803657939355250623845210995584602147389440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-280438040342797491007536738334694903221996773757356459375935564726659829952347299984411738005611151475290258122854935238044050212384020328 : Int) * 4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 - (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227 : Int) * 1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625) * (73396085319855249363817575676371722774645321284984499907908715700919141137691870562579411682274455486857097239803657939355250623845210995584602147389440000000000 : Int) = (-12677648639396589976573757902245298521662353494256244614782727068334428682094977943616577983368919447960573164211392037894308471406709388005816237262653681174163 : Int) * 1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 * 4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) = N3.frac (-12677648639396589976573757902245298521662353494256244614782727068334428682094977943616577983368919447960573164211392037894308471406709388005816237262653681174163) (73396085319855249363817575676371722774645321284984499907908715700919141137691870562579411682274455486857097239803657939355250623845210995584602147389440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (73396085319855249363817575676371722774645321284984499907908715700919141137691870562579411682274455486857097239803657939355250623845210995584602147389440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12677648639396589976573757902245298521662353494256244614782727068334428682094977943616577983368919447960573164211392037894308471406709388005816237262653681174163 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 73396085319855249363817575676371722774645321284984499907908715700919141137691870562579411682274455486857097239803657939355250623845210995584602147389440000000000) * (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 : Int) = (9317358875731584045899684796411494620902415808647469041119829307697885299928051136546007051006720211098706092891842174937390969421987469364373890587019911661422240155929 : Int) * 73396085319855249363817575676371722774645321284984499907908715700919141137691870562579411682274455486857097239803657939355250623845210995584602147389440000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) + ((q11EdgeS004G018082F01LogK : Rat) * L2.lo)) = N3.frac (9317358875731584045899684796411494620902415808647469041119829307697885299928051136546007051006720211098706092891842174937390969421987469364373890587019911661422240155929) (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (122326808866425415606362626127286204624408868808307499846514526168198568562819784270965686137124092478095162066339429898925417706408684992641003578982400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-280438040342797491007536738334694903221996773757356459375935564726659829952347299984411738005611151475290258122854935238044050212384020328 : Int) * 4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 + (138283508098259863244923478290876233536705782800060419891318350469365863721905397634316504571101162118547247147360334135379788230277300815613451227 : Int) * 1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625) * (122326808866425415606362626127286204624408868808307499846514526168198568562819784270965686137124092478095162066339429898925417706408684992641003578982400000000000 : Int) = (-21129414398987218074207219164095591464218324177105523461120808679002960128167535791689905495202970832699638747363567971136949621858899484213872827329221311460619 : Int) * 1623570341898677926366619942575021137510394697242777995916075388918407758442990957923276326863070474441196748717951335994273388858056640625 * 4765979566224366841806336082881280699652293589934058435578488032527216956992978607959702057290549057588123197389847918139951339210727986726272866713600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) = N3.frac (-21129414398987218074207219164095591464218324177105523461120808679002960128167535791689905495202970832699638747363567971136949621858899484213872827329221311460619) (122326808866425415606362626127286204624408868808307499846514526168198568562819784270965686137124092478095162066339429898925417706408684992641003578982400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (122326808866425415606362626127286204624408868808307499846514526168198568562819784270965686137124092478095162066339429898925417706408684992641003578982400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (925091049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (366980426599276246819087878381858613873226606424922499539543578504595705688459352812897058411372277434285486199018289696776253119226054977923010736947200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21129414398987218074207219164095591464218324177105523461120808679002960128167535791689905495202970832699638747363567971136949621858899484213872827329221311460619 : Int) * 925091049429 + (1 : Int) * 122326808866425415606362626127286204624408868808307499846514526168198568562819784270965686137124092478095162066339429898925417706408684992641003578982400000000000) * (366980426599276246819087878381858613873226606424922499539543578504595705688459352812897058411372277434285486199018289696776253119226054977923010736947200000000000 : Int) = (-63388243196564957673859468109779724934341238056671756782098949251820018355357004978061769731065741147283747163598649504260548084565361245264355886710863934381857 : Int) * 122326808866425415606362626127286204624408868808307499846514526168198568562819784270965686137124092478095162066339429898925417706408684992641003578982400000000000 * 925091049429 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) + ((q11EdgeS004G018082F01LogUp - q11EdgeS004G018082F01LogDown) / q11EdgeS004G018082F01LogDown)) = N3.frac (-63388243196564957673859468109779724934341238056671756782098949251820018355357004978061769731065741147283747163598649504260548084565361245264355886710863934381857) (366980426599276246819087878381858613873226606424922499539543578504595705688459352812897058411372277434285486199018289696776253119226054977923010736947200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (366980426599276246819087878381858613873226606424922499539543578504595705688459352812897058411372277434285486199018289696776253119226054977923010736947200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-63388243196564957673859468109779724934341238056671756782098949251820018355357004978061769731065741147283747163598649504260548084565361245264355886710863934381857 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 366980426599276246819087878381858613873226606424922499539543578504595705688459352812897058411372277434285486199018289696776253119226054977923010736947200000000000) * (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 : Int) = (9317358875735666001080126623636532439859904880211305962480255015857570993807700150745611572574422296096466902375277719809931362168708747231090983478419410600881713231591 : Int) * 366980426599276246819087878381858613873226606424922499539543578504595705688459352812897058411372277434285486199018289696776253119226054977923010736947200000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) + ((q11EdgeS004G018082F01LogUp - q11EdgeS004G018082F01LogDown) / q11EdgeS004G018082F01LogDown)) + ((q11EdgeS004G018082F01LogK : Rat) * L2.hi)) = N3.frac (9317358875735666001080126623636532439859904880211305962480255015857570993807700150745611572574422296096466902375277719809931362168708747231090983478419410600881713231591) (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2858575752232 : Int) * 3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 ≤ (9317358875731584045899684796411494620902415808647469041119829307697885299928051136546007051006720211098706092891842174937390969421987469364373890587019911661422240155929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998803747623809752112062437206115342951382172818671914502964436671606722739966103574831729280889919338746530133730190476688874080690276323866590878091857093886847483904 rfl
  have hInt115 : (9317358875731584045899684796411494620902415808647469041119829307697885299928051136546007051006720211098706092891842174937390969421987469364373890587019911661422240155929 : Int) * 1099511627776 < ((2858575752232 : Int)+1) * 3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2584989480884747345730592625116722683154346405549711870062890822162335715623894763738616106767667477480447671028557794843391722786751666819912810849908142906113152516095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) + ((q11EdgeS004G018082F01LogK : Rat) * L2.lo))) = N3.frac (2858575752232) 1099511627776 := root129_rdn_cert (2858575752232 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2858575752234 : Int)-1) * 3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 < (9317358875735666001080126623636532439859904880211305962480255015857570993807700150745611572574422296096466902375277719809931362168708747231090983478419410600881713231591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903167704071521905346492759992877737730940895660462896910651795990592526537010520615202756949429472751185980555819878414464191422159911485348658785962776098257676271615 rfl
  have hInt119 : (9317358875735666001080126623636532439859904880211305962480255015857570993807700150745611572574422296096466902375277719809931362168708747231090983478419410600881713231591 : Int) * 1099511627776 ≤ (2858575752234 : Int) * 3583793228508557097842655062322838026105728578368383784565855258833942438363860867313447836048557396819194201162287985320080596867441943143779401728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1680625524437035192496162302329960288374787682707920887655203462843349911826850346698245079099127924068008220606468106905616405445282031658430742942037223901742323728384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) + ((q11EdgeS004G018082F01LogUp - q11EdgeS004G018082F01LogDown) / q11EdgeS004G018082F01LogDown)) + ((q11EdgeS004G018082F01LogK : Rat) * L2.hi))) = N3.frac (2858575752234) 1099511627776 := root129_rup_cert (2858575752234 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082F01LogPositive.lo = N3.frac (357321969029) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G018082F01LogPositive.hi = N3.frac (1429287876117) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2858575752232 : Int) * 137438953472 = (357321969029 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) + ((q11EdgeS004G018082F01LogK : Rat) * L2.lo))) = q11EdgeS004G018082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2858575752234 : Int) * 549755813888 = (1429287876117 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082F01LogY * q11EdgeS004G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F01LogY) * q11EdgeS004G018082F01LogP6) / ((1 : Rat) - (q11EdgeS004G018082F01LogY ^ 2))))) + ((q11EdgeS004G018082F01LogUp - q11EdgeS004G018082F01LogDown) / q11EdgeS004G018082F01LogDown)) + ((q11EdgeS004G018082F01LogK : Rat) * L2.hi))) = q11EdgeS004G018082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082F01LogValue : QI := ⟨((357321969029 : Rat) / 137438953472), ((1429287876117 : Rat) / 549755813888)⟩
theorem q11EdgeS004G018082F01LogValue_exact : logI q11EdgeS004G018082F01LogArgument = q11EdgeS004G018082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082F01LogArgument q11EdgeS004G018082F01LogK q11EdgeS004G018082F01LogPositive q11EdgeS004G018082F01LogValue q11EdgeS004G018082F01LogK_exact q11EdgeS004G018082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F01LogArgument = N3.frac (27373370065572433162101432535442197520838041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (27373370065572433162101432535442197520838041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27373370065572433162101432535442197520838040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F01LogPositive.lo = N3.frac (357321969029) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G018082F01LogPositive.hi = N3.frac (1429287876117) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G018082F01LogValue.lo = N3.frac (357321969029) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G018082F01LogValue.hi = N3.frac (1429287876117) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (357321969029 : Int) * 137438953472 = (357321969029 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G018082F01LogPositive.lo = q11EdgeS004G018082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1429287876117 : Int) * 549755813888 = (1429287876117 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G018082F01LogPositive.hi = q11EdgeS004G018082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082F01AtanMagnitude : Rat := ((5120530634960147263429 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082F01AtanReduced : Rat := ((1074027970775000000000 : Rat) / 5120530634960147263429)
def q11EdgeS004G018082F01AtanRatio : Rat := ((-824418751860147263429 : Rat) / 21556150510615589053716)
def q11EdgeS004G018082F01AtanDown : Rat := ((-42051014785 : Rat) / 1099511627776)
def q11EdgeS004G018082F01AtanUp : Rat := ((-328523553 : Rat) / 8589934592)
def q11EdgeS004G018082F01AtanIndex : Nat := 1
theorem q11EdgeS004G018082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082F01AtanArgument = q11EdgeS004G018082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082F01AtanArgument = N3.frac (5120530634960147263429) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (5120530634960147263429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5120530634960147263429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082F01AtanMagnitude = N3.frac (5120530634960147263429) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5120530634960147263429 : Int) * 1074027970775000000000 = (5120530634960147263429 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082F01AtanArgument = q11EdgeS004G018082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082F01AtanMagnitude = q11EdgeS004G018082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G018082F01AtanMagnitude = N3.frac (5120530634960147263429) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (5120530634960147263429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4046502664185147263428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (5120530634960147263429 : Int) = (1074027970775000000000 : Int) * 1 * (5120530634960147263429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082F01AtanMagnitude) = N3.frac (1074027970775000000000) (5120530634960147263429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082F01AtanReduced = N3.frac (1074027970775000000000) (5120530634960147263429) := rfl
  have hInt14 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 5120530634960147263429 = (1074027970775000000000 : Int) * 5120530634960147263429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082F01AtanMagnitude) = q11EdgeS004G018082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082F01AtanIndex_exact : atIdx q11EdgeS004G018082F01AtanReduced = q11EdgeS004G018082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G018082F01AtanReduced = N3.frac (1074027970775000000000) (5120530634960147263429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5120530634960147263429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5120530634960147263428 rfl
  have hInt12 : (1 : Int) * 5120530634960147263429 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3471693131239852736571 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5120530634960147263429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5120530634960147263428 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1074027970775000000000 : Int) * 8 < (3 : Int) * 5120530634960147263429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6769368138680441790286 rfl
  have hBridge25 : q11EdgeS004G018082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G018082F01AtanIndex]
theorem q11EdgeS004G018082F01AtanRatio_exact : (q11EdgeS004G018082F01AtanReduced - (q11EdgeS004G018082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082F01AtanReduced * ((q11EdgeS004G018082F01AtanIndex : Rat) / 4)) = q11EdgeS004G018082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G018082F01AtanReduced = N3.frac (1074027970775000000000) (5120530634960147263429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G018082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G018082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20482122539840589053716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 4 - (1 : Int) * 5120530634960147263429) * (20482122539840589053716 : Int) = (-824418751860147263429 : Int) * 5120530634960147263429 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082F01AtanReduced - ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-824418751860147263429) (20482122539840589053716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (5120530634960147263429 : Int) = (268506992693750000000 : Int) * 5120530634960147263429 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082F01AtanReduced * ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (5120530634960147263429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5120530634960147263429 + (268506992693750000000 : Int) * 1) * (5120530634960147263429 : Int) = (5389037627653897263429 : Int) * 1 * 5120530634960147263429 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082F01AtanReduced * ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5389037627653897263429) (5120530634960147263429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20482122539840589053716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5120530634960147263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21556150510615589053716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5389037627653897263429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-824418751860147263429 : Int) * 5120530634960147263429 * (21556150510615589053716 : Int) = (-824418751860147263429 : Int) * 20482122539840589053716 * (5389037627653897263429 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082F01AtanReduced - ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F01AtanReduced * ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-824418751860147263429) (21556150510615589053716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082F01AtanRatio = N3.frac (-824418751860147263429) (21556150510615589053716) := rfl
  have hInt35 : (21556150510615589053716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21556150510615589053716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-824418751860147263429 : Int) * 21556150510615589053716 = (-824418751860147263429 : Int) * 21556150510615589053716 := rfl
  have hBridge38 : ((q11EdgeS004G018082F01AtanReduced - ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F01AtanReduced * ((q11EdgeS004G018082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082F01AtanDown_exact : rdn q11EdgeS004G018082F01AtanRatio = q11EdgeS004G018082F01AtanDown := by
  have hBridge1 : q11EdgeS004G018082F01AtanRatio = N3.frac (-824418751860147263429) (21556150510615589053716) := rfl
  have hInt2 : 0 < (21556150510615589053716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-42051014785 : Int) * 21556150510615589053716 ≤ (-824418751860147263429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2772689233404009787156 rfl
  have hInt4 : (-824418751860147263429 : Int) * 1099511627776 < ((-42051014785 : Int)+1) * 21556150510615589053716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18783461277211579266559 rfl
  have hBridge5 : (rdn q11EdgeS004G018082F01AtanRatio) = N3.frac (-42051014785) 1099511627776 := root129_rdn_cert (-42051014785 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42051014785 : Int) * 1099511627776 = (-42051014785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082F01AtanRatio) = q11EdgeS004G018082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082F01AtanUp_exact : rup q11EdgeS004G018082F01AtanRatio = q11EdgeS004G018082F01AtanUp := by
  have hBridge1 : q11EdgeS004G018082F01AtanRatio = N3.frac (-824418751860147263429) (21556150510615589053716) := rfl
  have hInt2 : 0 < (21556150510615589053716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-42051014784 : Int)-1) * 21556150510615589053716 < (-824418751860147263429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2772689233404009787155 rfl
  have hInt4 : (-824418751860147263429 : Int) * 1099511627776 ≤ (-42051014784 : Int) * 21556150510615589053716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18783461277211579266560 rfl
  have hBridge5 : (rup q11EdgeS004G018082F01AtanRatio) = N3.frac (-42051014784) 1099511627776 := root129_rup_cert (-42051014784 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F01AtanUp = N3.frac (-328523553) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42051014784 : Int) * 8589934592 = (-328523553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082F01AtanRatio) = q11EdgeS004G018082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082F01AtanH0 : Rat := ((1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G018082F01AtanH1 : Rat := ((492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G018082F01AtanH2 : Rat := ((1223147213483833436290499286331281464493396576358023447325936611427825085893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G018082F01AtanH3 : Rat := ((144524253966760994831535844980394329229423040052799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082F01AtanH4 : Rat := ((13282269425160886324401911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F01AtanP1 : Rat := ((1768287844448288596225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082F01AtanP2 : Rat := ((3126841900823574886817946243305381084250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082F01AtanP3 : Rat := ((5529156524737908627321561240480152129616801627149881137328890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082F01AtanP4 : Rat := ((9777140272745986928458499565226913104242319738608915429792887984921837324417812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082F01AtanP5 : Rat := ((17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082F01AtanP6 : Rat := ((30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082F01AtanH6_exact : hsum (-q11EdgeS004G018082F01AtanDown ^ 2) 6 0 = q11EdgeS004G018082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge8 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (-1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082F01AtanH5_exact : hsum (-q11EdgeS004G018082F01AtanDown ^ 2) 5 1 = q11EdgeS004G018082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge8 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (-1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1768287844448288596225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH6)) = q11EdgeS004G018082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F01AtanDown ^ 2) 5 0 q11EdgeS004G018082F01AtanH6 q11EdgeS004G018082F01AtanH5 q11EdgeS004G018082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4459ec875b65b28d : q11EdgeS004G018082F01AtanH4 = N3.frac (13282269425160886324401911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanH4_exact : hsum (-q11EdgeS004G018082F01AtanDown ^ 2) 4 2 = q11EdgeS004G018082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge8 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (-1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F01AtanH4 = N3.frac (13282269425160886324401911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4459ec875b65b28d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1768287844448288596225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1768287844448288596225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH5) = N3.frac (-1768287844448288596225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1768287844448288596225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282269425160886324401911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH5)) = N3.frac (13282269425160886324401911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282269425160886324401911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282269425160886324401911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH5)) = q11EdgeS004G018082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F01AtanDown ^ 2) 4 1 q11EdgeS004G018082F01AtanH5 q11EdgeS004G018082F01AtanH4 q11EdgeS004G018082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ede7b205da4d4f5 : q11EdgeS004G018082F01AtanH3 = N3.frac (144524253966760994831535844980394329229423040052799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanH3_exact : hsum (-q11EdgeS004G018082F01AtanDown ^ 2) 3 3 = q11EdgeS004G018082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge8 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (-1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F01AtanH3 = N3.frac (144524253966760994831535844980394329229423040052799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ede7b205da4d4f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F01AtanH4 = N3.frac (13282269425160886324401911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4459ec875b65b28d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1768287844448288596225 : Int) * (13282269425160886324401911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23486875571199152946993351216812816644897385975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH4) = N3.frac (-23486875571199152946993351216812816644897385975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23486875571199152946993351216812816644897385975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144524253966760994831535844980394329229423040052799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH4)) = N3.frac (144524253966760994831535844980394329229423040052799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144524253966760994831535844980394329229423040052799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144524253966760994831535844980394329229423040052799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH4)) = q11EdgeS004G018082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F01AtanDown ^ 2) 3 2 q11EdgeS004G018082F01AtanH4 q11EdgeS004G018082F01AtanH3 q11EdgeS004G018082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db13e87c3ec99d03 : q11EdgeS004G018082F01AtanH2 = N3.frac (1223147213483833436290499286331281464493396576358023447325936611427825085893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanH2_exact : hsum (-q11EdgeS004G018082F01AtanDown ^ 2) 2 4 = q11EdgeS004G018082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge8 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (-1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F01AtanH2 = N3.frac (1223147213483833436290499286331281464493396576358023447325936611427825085893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db13e87c3ec99d03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F01AtanH3 = N3.frac (144524253966760994831535844980394329229423040052799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ede7b205da4d4f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1768287844448288596225 : Int) * (144524253966760994831535844980394329229423040052799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-255560481517380822145176336712213395009952835356098130467297213592083775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH3) = N3.frac (-255560481517380822145176336712213395009952835356098130467297213592083775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-255560481517380822145176336712213395009952835356098130467297213592083775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223147213483833436290499286331281464493396576358023447325936611427825085893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH3)) = N3.frac (1223147213483833436290499286331281464493396576358023447325936611427825085893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223147213483833436290499286331281464493396576358023447325936611427825085893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223147213483833436290499286331281464493396576358023447325936611427825085893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH3)) = q11EdgeS004G018082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F01AtanDown ^ 2) 2 3 q11EdgeS004G018082F01AtanH3 q11EdgeS004G018082F01AtanH2 q11EdgeS004G018082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_71592326402a5b66 : q11EdgeS004G018082F01AtanH1 = N3.frac (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanH1_exact : hsum (-q11EdgeS004G018082F01AtanDown ^ 2) 1 5 = q11EdgeS004G018082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge8 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (-1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F01AtanH1 = N3.frac (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71592326402a5b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F01AtanH2 = N3.frac (1223147213483833436290499286331281464493396576358023447325936611427825085893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db13e87c3ec99d03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1768287844448288596225 : Int) * (1223147213483833436290499286331281464493396576358023447325936611427825085893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-432575269914851700644485284719333253396001056453643517154237474023950787262632157070362604110785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH2) = N3.frac (-432575269914851700644485284719333253396001056453643517154237474023950787262632157070362604110785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-432575269914851700644485284719333253396001056453643517154237474023950787262632157070362604110785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH2)) = N3.frac (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH2)) = q11EdgeS004G018082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F01AtanDown ^ 2) 1 4 q11EdgeS004G018082F01AtanH2 q11EdgeS004G018082F01AtanH1 q11EdgeS004G018082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9673f97aa93ae557 : q11EdgeS004G018082F01AtanH0 = N3.frac (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanH0_exact : hsum (-q11EdgeS004G018082F01AtanDown ^ 2) 0 6 = q11EdgeS004G018082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge8 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (-1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F01AtanH0 = N3.frac (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9673f97aa93ae557
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F01AtanH1 = N3.frac (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71592326402a5b66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1768287844448288596225 : Int) * (492980430027815377332605528840447205219828743607933146340612373932908805868065334898233879478238271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-871731301969076018557085694703656625959554344712922404645683736288225729794304270411871997688443566207912993942661126975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH1) = N3.frac (-871731301969076018557085694703656625959554344712922404645683736288225729794304270411871997688443566207912993942661126975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-871731301969076018557085694703656625959554344712922404645683736288225729794304270411871997688443566207912993942661126975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH1)) = N3.frac (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F01AtanDown ^ 2)) * q11EdgeS004G018082F01AtanH1)) = q11EdgeS004G018082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F01AtanDown ^ 2) 0 5 q11EdgeS004G018082F01AtanH1 q11EdgeS004G018082F01AtanH0 q11EdgeS004G018082F01AtanH1_exact hBridge33
theorem q11EdgeS004G018082F01AtanP0_exact : (q11EdgeS004G018082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b868c60e1da6d00 : q11EdgeS004G018082F01AtanP1 = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanP1_exact : (q11EdgeS004G018082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G018082F01AtanP1 = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b868c60e1da6d00
  have hBridge2 : q11EdgeS004G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge10 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1768287844448288596225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01AtanP0 * (q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1768287844448288596225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1768287844448288596225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F01AtanP0 * (q11EdgeS004G018082F01AtanDown ^ 2)) = q11EdgeS004G018082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01AtanDown ^ 2) 0 q11EdgeS004G018082F01AtanP0 q11EdgeS004G018082F01AtanP1 q11EdgeS004G018082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d4cdcd96a1ab250 : q11EdgeS004G018082F01AtanP2 = N3.frac (3126841900823574886817946243305381084250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanP2_exact : (q11EdgeS004G018082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G018082F01AtanP2 = N3.frac (3126841900823574886817946243305381084250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d4cdcd96a1ab250
  have hBridge2 : q11EdgeS004G018082F01AtanP1 = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b868c60e1da6d00
  have hBridge3 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge10 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1768287844448288596225 : Int) * (1768287844448288596225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3126841900823574886817946243305381084250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01AtanP1 * (q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (3126841900823574886817946243305381084250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3126841900823574886817946243305381084250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3126841900823574886817946243305381084250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F01AtanP1 * (q11EdgeS004G018082F01AtanDown ^ 2)) = q11EdgeS004G018082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01AtanDown ^ 2) 1 q11EdgeS004G018082F01AtanP1 q11EdgeS004G018082F01AtanP2 q11EdgeS004G018082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0216b0e9428bff6c : q11EdgeS004G018082F01AtanP3 = N3.frac (5529156524737908627321561240480152129616801627149881137328890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanP3_exact : (q11EdgeS004G018082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G018082F01AtanP3 = N3.frac (5529156524737908627321561240480152129616801627149881137328890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0216b0e9428bff6c
  have hBridge2 : q11EdgeS004G018082F01AtanP2 = N3.frac (3126841900823574886817946243305381084250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d4cdcd96a1ab250
  have hBridge3 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge10 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3126841900823574886817946243305381084250625 : Int) * (1768287844448288596225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5529156524737908627321561240480152129616801627149881137328890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01AtanP2 * (q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (5529156524737908627321561240480152129616801627149881137328890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5529156524737908627321561240480152129616801627149881137328890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5529156524737908627321561240480152129616801627149881137328890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F01AtanP2 * (q11EdgeS004G018082F01AtanDown ^ 2)) = q11EdgeS004G018082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01AtanDown ^ 2) 2 q11EdgeS004G018082F01AtanP2 q11EdgeS004G018082F01AtanP3 q11EdgeS004G018082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b33cad3afaed9ee : q11EdgeS004G018082F01AtanP4 = N3.frac (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanP4_exact : (q11EdgeS004G018082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G018082F01AtanP4 = N3.frac (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b33cad3afaed9ee
  have hBridge2 : q11EdgeS004G018082F01AtanP3 = N3.frac (5529156524737908627321561240480152129616801627149881137328890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0216b0e9428bff6c
  have hBridge3 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge10 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5529156524737908627321561240480152129616801627149881137328890625 : Int) * (1768287844448288596225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01AtanP3 * (q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F01AtanP3 * (q11EdgeS004G018082F01AtanDown ^ 2)) = q11EdgeS004G018082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01AtanDown ^ 2) 3 q11EdgeS004G018082F01AtanP3 q11EdgeS004G018082F01AtanP4 q11EdgeS004G018082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc4afc3f16f86ef1 : q11EdgeS004G018082F01AtanP5 = N3.frac (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanP5_exact : (q11EdgeS004G018082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G018082F01AtanP5 = N3.frac (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc4afc3f16f86ef1
  have hBridge2 : q11EdgeS004G018082F01AtanP4 = N3.frac (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b33cad3afaed9ee
  have hBridge3 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge10 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9777140272745986928458499565226913104242319738608915429792887984921837324417812890625 : Int) * (1768287844448288596225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01AtanP4 * (q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F01AtanP4 * (q11EdgeS004G018082F01AtanDown ^ 2)) = q11EdgeS004G018082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01AtanDown ^ 2) 4 q11EdgeS004G018082F01AtanP4 q11EdgeS004G018082F01AtanP5 q11EdgeS004G018082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_301250cfae843c7c : q11EdgeS004G018082F01AtanP6 = N3.frac (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanP6_exact : (q11EdgeS004G018082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G018082F01AtanP6 = N3.frac (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_301250cfae843c7c
  have hBridge2 : q11EdgeS004G018082F01AtanP5 = N3.frac (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc4afc3f16f86ef1
  have hBridge3 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42051014785 : Int) * (-42051014785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1768287844448288596225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F01AtanDown ^ 2) = (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanDown) := pow_two q11EdgeS004G018082F01AtanDown
  have hBridge10 : (q11EdgeS004G018082F01AtanDown ^ 2) = N3.frac (1768287844448288596225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17288798297762553673340274545830895817141344523234249232385398893682536528162782332069760318622990712890625 : Int) * (1768287844448288596225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F01AtanP5 * (q11EdgeS004G018082F01AtanDown ^ 2)) = N3.frac (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F01AtanP5 * (q11EdgeS004G018082F01AtanDown ^ 2)) = q11EdgeS004G018082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F01AtanDown ^ 2) 5 q11EdgeS004G018082F01AtanP5 q11EdgeS004G018082F01AtanP6 q11EdgeS004G018082F01AtanP5_exact hBridge19
def q11EdgeS004G018082F01AtanSeries : QI := ⟨((-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505 : Rat) / (693 * 2 ^ 520)), ((-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS004G018082F01AtanShifted : QI := ⟨((234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723 : Rat) / (330448150634765625 * 2 ^ 520)), ((234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G018082F01AtanPositive : QI := ⟨((1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779 : Rat) / (330448150634765625 * 2 ^ 520)), ((1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G018082F01AtanValue : QI := ⟨((1499782467691 : Rat) / 1099511627776), ((1499782467693 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bd3aa34894fad498 : q11EdgeS004G018082F01AtanSeries.lo = N3.frac (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7b94452257cb68e : q11EdgeS004G018082F01AtanSeries.hi = N3.frac (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanSeries_exact : atser q11EdgeS004G018082F01AtanRatio = q11EdgeS004G018082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082F01AtanRatio q11EdgeS004G018082F01AtanDown q11EdgeS004G018082F01AtanUp q11EdgeS004G018082F01AtanH0 q11EdgeS004G018082F01AtanP6 q11EdgeS004G018082F01AtanSeries
    q11EdgeS004G018082F01AtanDown_exact q11EdgeS004G018082F01AtanUp_exact q11EdgeS004G018082F01AtanH0_exact q11EdgeS004G018082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F01AtanDown = N3.frac (-42051014785) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082F01AtanUp = N3.frac (-328523553) (8589934592) := rfl
  have hBridge6 : q11EdgeS004G018082F01AtanH0 = N3.frac (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9673f97aa93ae557
  have hBridge7 : q11EdgeS004G018082F01AtanP6 = N3.frac (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_301250cfae843c7c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42051014785 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42051014784 rfl
  have hBridge11 : q11EdgeS004G018082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-42051014785 : Int) * (1788627434212258576612994900503383572284526560085938971987001250346380576327876643607932357825447073618872985183171351782593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-75213598680916300233396103784197386540662742604899010581633090406129135986400361748013339322197785341982211354974624446998254348637505 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanH0) = N3.frac (-75213598680916300233396103784197386540662742604899010581633090406129135986400361748013339322197785341982211354974624446998254348637505) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G018082F01AtanDown) = N3.frac (42051014785) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42051014785) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42051014785 : Int) * (30571571875051787178286299099608322835988118062351616110823205472017712016071823972024307401348385948537095520755450293212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1285565620918492875274790594400561771285189482724273360944870811824909711769708427469511576913485906457819652864244714649227848824462890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G018082F01AtanDown) * q11EdgeS004G018082F01AtanP6) = N3.frac (1285565620918492875274790594400561771285189482724273360944870811824909711769708427469511576913485906457819652864244714649227848824462890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1285565620918492875274790594400561771285189482724273360944870811824909711769708427469511576913485906457819652864244714649227848824462890625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (98889663147576375021137738030812443945014575594174873918836216294223823982285263651500890531806608189063050220326516511479065294189453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G018082F01AtanDown) * q11EdgeS004G018082F01AtanP6) / (13 : Rat)) = N3.frac (98889663147576375021137738030812443945014575594174873918836216294223823982285263651500890531806608189063050220326516511479065294189453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-75213598680916300233396103784197386540662742604899010581633090406129135986400361748013339322197785341982211354974624446998254348637505 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (98889663147576375021137738030812443945014575594174873918836216294223823982285263651500890531806608189063050220326516511479065294189453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanH0) - (((-q11EdgeS004G018082F01AtanDown) * q11EdgeS004G018082F01AtanP6) / (13 : Rat))) = N3.frac (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-75213598680916300233396103784197386540662742604899010581633090406129135986400361748013339322197785341982211354974624446998254348637505 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (98889663147576375021137738030812443945014575594174873918836216294223823982285263651500890531806608189063050220326516511479065294189453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-90927661431492529945510852795132400609000071379416338663358089438931090340249736935509766152104071560401135385765995458245197227939935567015019737601017715255 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanH0) + (((-q11EdgeS004G018082F01AtanDown) * q11EdgeS004G018082F01AtanP6) / (13 : Rat))) = N3.frac (-90927661431492529945510852795132400609000071379416338663358089438931090340249736935509766152104071560401135385765995458245197227939935567015019737601017715255) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-328523553 : Int) * 1099511627776 - (-42051014785 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G018082F01AtanUp - q11EdgeS004G018082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-90927661431492529945510852795132400609000071379416338663358089438931090340249736935509766152104071560401135385765995458245197227939935567015019737601017715255 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanH0) + (((-q11EdgeS004G018082F01AtanDown) * q11EdgeS004G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F01AtanUp - q11EdgeS004G018082F01AtanDown)) = N3.frac (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G018082F01AtanSeries.lo = N3.frac (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd3aa34894fad498
  have hBridge53 : q11EdgeS004G018082F01AtanSeries.hi = N3.frac (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7b94452257cb68e
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanH0) - (((-q11EdgeS004G018082F01AtanDown) * q11EdgeS004G018082F01AtanP6) / (13 : Rat))) = q11EdgeS004G018082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G018082F01AtanDown * q11EdgeS004G018082F01AtanH0) + (((-q11EdgeS004G018082F01AtanDown) * q11EdgeS004G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F01AtanUp - q11EdgeS004G018082F01AtanDown)) = q11EdgeS004G018082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bf353beafe499550 : q11EdgeS004G018082F01AtanShifted.lo = N3.frac (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b0b53b7ee072cae : q11EdgeS004G018082F01AtanShifted.hi = N3.frac (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanShifted_exact : atanS q11EdgeS004G018082F01AtanReduced = q11EdgeS004G018082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082F01AtanReduced q11EdgeS004G018082F01AtanRatio q11EdgeS004G018082F01AtanIndex q11EdgeS004G018082F01AtanSeries q11EdgeS004G018082F01AtanShifted
    q11EdgeS004G018082F01AtanIndex_exact q11EdgeS004G018082F01AtanRatio_exact q11EdgeS004G018082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082F01AtanSeries.lo = N3.frac (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd3aa34894fad498
  have hBridge9 : q11EdgeS004G018082F01AtanSeries.hi = N3.frac (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7b94452257cb68e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-90927661431492530082571925917673256388296976290122385971148291212457465591756732719303986191551446981381369662849954408286584833312487451925004235347599746505 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G018082F01AtanSeries.lo) = N3.frac (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-90927661429329158200141870178784953728753407129532560150491264431385694567229354320507668577360699430978135449752235394978062438273390119869272955883758623287 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G018082F01AtanSeries.hi) = N3.frac (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082F01AtanShifted.lo = N3.frac (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf353beafe499550
  have hBridge21 : q11EdgeS004G018082F01AtanShifted.hi = N3.frac (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b0b53b7ee072cae
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G018082F01AtanSeries.lo) = q11EdgeS004G018082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G018082F01AtanSeries.hi) = q11EdgeS004G018082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2e27b394ec28c562 : q11EdgeS004G018082F01AtanPositive.lo = N3.frac (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9dfe583f8ba13087 : q11EdgeS004G018082F01AtanPositive.hi = N3.frac (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F01AtanPositive_exact : atanP q11EdgeS004G018082F01AtanMagnitude = q11EdgeS004G018082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082F01AtanMagnitude q11EdgeS004G018082F01AtanReduced q11EdgeS004G018082F01AtanShifted q11EdgeS004G018082F01AtanPositive
    q11EdgeS004G018082F01AtanReduced_exact q11EdgeS004G018082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F01AtanMagnitude = N3.frac (5120530634960147263429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (5120530634960147263429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4046502664185147263428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082F01AtanShifted.lo = N3.frac (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf353beafe499550
  have hBridge24 : q11EdgeS004G018082F01AtanShifted.hi = N3.frac (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b0b53b7ee072cae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (234504423584482783222342187513755447899161648459218054570662167532359428354175984926988571713136573582663976696806531588441714387610456391840059653887388619397692598258632541 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F01AtanShifted.hi) = N3.frac (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (234504423583451207119519234996551728191660224425884642724394111881614474400796477110668200542956575568917634970467140347412075744901967180435518248616027860911844266041538723 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F01AtanShifted.lo) = N3.frac (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082F01AtanPositive.lo = N3.frac (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e27b394ec28c562
  have hBridge46 : q11EdgeS004G018082F01AtanPositive.hi = N3.frac (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dfe583f8ba13087
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F01AtanShifted.hi) = q11EdgeS004G018082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F01AtanShifted.lo) = q11EdgeS004G018082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082F01AtanValue_exact : atanI q11EdgeS004G018082F01AtanArgument = q11EdgeS004G018082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082F01AtanArgument q11EdgeS004G018082F01AtanMagnitude q11EdgeS004G018082F01AtanPositive q11EdgeS004G018082F01AtanValue
    q11EdgeS004G018082F01AtanMagnitude_exact q11EdgeS004G018082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F01AtanArgument = N3.frac (5120530634960147263429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (5120530634960147263429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5120530634960147263429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F01AtanPositive.lo = N3.frac (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e27b394ec28c562
  have hBridge10 : q11EdgeS004G018082F01AtanPositive.hi = N3.frac (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dfe583f8ba13087
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1499782467691 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 588014016638613274964889226381202607950519782995262731762497165991672527673578547317484171055073805313337285349174741754624999072953720939787798467908877051765938243453845504 rfl
  have hInt13 : (1547139651681709288314040014629736741095410106458622449882244165288611121967724142196750347340700914993234240687643706443114379109292012485629461267544530160870378150367983779 : Int) * 1099511627776 < ((1499782467691 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 546215828997399882994681003569560498292546685958659217793463293053637832780641185949568915935851985139444950701024822850068780320195567753190536341809906948234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS004G018082F01AtanPositive.lo) = N3.frac (1499782467691) 1099511627776 := root129_rdn_cert (1499782467691 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1499782467693 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 588014097227781507167207682402787210088651112852732327554132428722478446263492224894224799337025421293121774562180301593473426605712992748428937584460999908716702187957256191 rfl
  have hInt17 : (1547139651682740864422534116375120526592709381641709677259727553284125685668883452308297270313152011673315847848937726636407928932251499520057471569781637362821118156633671517 : Int) * 1099511627776 ≤ (1499782467693 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 546215748408231650792362547547975896154415356101189622001828030322831914190727508372828287653900369159660461488019263011220352787436295944549397225257784091283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS004G018082F01AtanPositive.hi) = N3.frac (1499782467693) 1099511627776 := root129_rup_cert (1499782467693 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082F01AtanValue.lo = N3.frac (1499782467691) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082F01AtanValue.hi = N3.frac (1499782467693) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1499782467691 : Int) * 1099511627776 = (1499782467691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082F01AtanPositive.lo) = q11EdgeS004G018082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1499782467693 : Int) * 1099511627776 = (1499782467693 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082F01AtanPositive.hi) = q11EdgeS004G018082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082F01 : EV := ⟨⟨((1156906124831 : Rat) / 549755813888), ((578453062417 : Rat) / 274877906944)⟩, ⟨((357321969029 : Rat) / 274877906944), ((1429287876117 : Rat) / 1099511627776)⟩, ⟨((1499782467691 : Rat) / 1099511627776), ((1499782467693 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082F01AtU_exact : edge q11EdgeS004G018082F01U q11EdgeS004G018082Y = q11EdgeS004G018082F01 := by
  refine q11Edge082_exact q11EdgeS004G018082F01U q11EdgeS004G018082Y q11EdgeS004G018082F01LogArgument q11EdgeS004G018082F01AtanArgument q11EdgeS004G018082F01LogValue q11EdgeS004G018082F01AtanValue q11EdgeS004G018082F01
    q11EdgeS004G018082F01LogArgument_exact q11EdgeS004G018082F01AtanArgument_exact q11EdgeS004G018082F01LogValue_exact q11EdgeS004G018082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F01U = N3.frac (5120530634960147263429) (1425974688813266605000) := rfl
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
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (5120530634960147263429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5120530634960147263429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082F01LogValue.lo = N3.frac (357321969029) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G018082F01LogValue.hi = N3.frac (1429287876117) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (357321969029 : Int) * (274877906944 : Int) = (357321969029 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.lo) = N3.frac (357321969029) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1429287876117 : Int) * (1099511627776 : Int) = (1429287876117 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.hi) = N3.frac (1429287876117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082F01AtanValue.lo = N3.frac (1499782467691) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082F01AtanValue.hi = N3.frac (1499782467693) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((357321969029 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (82444062085 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.lo) - (1 : Rat)) = N3.frac (82444062085) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (78393787563222491128370561024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5120530634960147263429 : Int) * (82444062085 : Int) * (78393787563222491128370561024000 : Int) = (84431469115359770497376665197893 : Int) * 1425974688813266605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.lo) - (1 : Rat))) = N3.frac (84431469115359770497376665197893) (78393787563222491128370561024000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (1499782467691 : Int) * (4899611722701405695523160064 : Int) = (5033776001181521030407890625 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.lo) = N3.frac (5033776001181521030407890625) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (78393787563222491128370561024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6030291351017114702182350848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((84431469115359770497376665197893 : Int) * 4899611722701405695523160064 + (5033776001181521030407890625 : Int) * 78393787563222491128370561024000) * (6030291351017114702182350848000 : Int) = (12690145010328008229530993476761 : Int) * 78393787563222491128370561024000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.lo)) = N3.frac (12690145010328008229530993476761) (6030291351017114702182350848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1429287876117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (329776248341 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.hi) - (1 : Rat)) = N3.frac (329776248341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5120530634960147263429 : Int) * (329776248341 : Int) * (1567875751264449822567411220480000 : Int) = (1688629382312315940582493451221289 : Int) * 1425974688813266605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.hi) - (1 : Rat))) = N3.frac (1688629382312315940582493451221289) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (1499782467693 : Int) * (4899611722701405695523160064 : Int) = (5033776001188233705225234375 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.hi) = N3.frac (5033776001188233705225234375) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1688629382312315940582493451221289 : Int) * 4899611722701405695523160064 + (5033776001188233705225234375 : Int) * 1567875751264449822567411220480000) * (1567875751264449822567411220480000 : Int) = (3299437702692550726254568451221289 : Int) * 1567875751264449822567411220480000 * 4899611722701405695523160064 := rfl
  have hBridge77 : ((q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.hi)) = N3.frac (3299437702692550726254568451221289) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6030291351017114702182350848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2313812249662 : Int) * 6030291351017114702182350848000 ≤ (12690145010328008229530993476761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5021179214706114113271324737536 rfl
  have hInt80 : (12690145010328008229530993476761 : Int) * 1099511627776 < ((2313812249662 : Int)+1) * 6030291351017114702182350848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009112136311000588911026110463 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.lo))) = N3.frac (2313812249662) 1099511627776 := root129_rdn_cert (2313812249662 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1567875751264449822567411220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2313812249668 : Int)-1) * 1567875751264449822567411220480000 < (3299437702692550726254568451221289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458023297870795739607779994763263 rfl
  have hInt84 : (3299437702692550726254568451221289 : Int) * 1099511627776 ≤ (2313812249668 : Int) * 1567875751264449822567411220480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109852453393654082959631225716736 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.hi))) = N3.frac (2313812249668) 1099511627776 := root129_rup_cert (2313812249668 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082F01.g.lo = N3.frac (1156906124831) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2313812249662 : Int) * 549755813888 = (1156906124831 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.lo))) = q11EdgeS004G018082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082F01.g.hi = N3.frac (578453062417) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2313812249668 : Int) * 274877906944 = (578453062417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F01AtanValue.hi))) = q11EdgeS004G018082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082F01.l.lo = N3.frac (357321969029) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (357321969029 : Int) * 274877906944 = (357321969029 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.lo) = q11EdgeS004G018082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082F01.l.hi = N3.frac (1429287876117) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1429287876117 : Int) * 1099511627776 = (1429287876117 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F01LogValue.hi) = q11EdgeS004G018082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082F01.a.lo = N3.frac (1499782467691) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1499782467691 : Int) * 1099511627776 = (1499782467691 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082F01AtanValue.lo = q11EdgeS004G018082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082F01.a.hi = N3.frac (1499782467693) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1499782467693 : Int) * 1099511627776 = (1499782467693 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082F01AtanValue.hi = q11EdgeS004G018082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082F01_exact : edge (q11EdgeS004G018082X + frequencyEdge 1) q11EdgeS004G018082Y = q11EdgeS004G018082F01 := by
  rw [q11EdgeS004G018082F01U_exact]
  exact q11EdgeS004G018082F01AtU_exact

end Li2Lean.P0.Q11Data
end
