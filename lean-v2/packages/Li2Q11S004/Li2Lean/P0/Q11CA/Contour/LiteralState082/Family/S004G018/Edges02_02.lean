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
def q11EdgeS004G018082P02U : Rat := ((2268581257333614053429 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082P02LogArgument : Rat := ((6299997003132425480573575297151327666658041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082P02AtanArgument : Rat := ((2268581257333614053429 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082P02U_exact : q11EdgeS004G018082X - pinnedEdge 2 = q11EdgeS004G018082P02U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (16 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (2268581257333614053429 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 2) = N3.frac (2268581257333614053429) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P02U = N3.frac (2268581257333614053429) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2268581257333614053429 : Int) * 1425974688813266605000 = (2268581257333614053429 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 2) = q11EdgeS004G018082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P02LogArgument_exact : q11EdgeS004G018082P02U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P02LogArgument := by
  have hBridge1 : q11EdgeS004G018082P02U = N3.frac (2268581257333614053429) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2268581257333614053429 : Int) * (2268581257333614053429 : Int) * (2033403813136092531312791050808226025000000 : Int) = (5146460921125361226472950297151327666658041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082P02U * q11EdgeS004G018082P02U) = N3.frac (5146460921125361226472950297151327666658041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02U ^ 2) = (q11EdgeS004G018082P02U * q11EdgeS004G018082P02U) := pow_two q11EdgeS004G018082P02U
  have hBridge8 : (q11EdgeS004G018082P02U ^ 2) = N3.frac (5146460921125361226472950297151327666658041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5146460921125361226472950297151327666658041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (6299997003132425480573575297151327666658041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P02U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (6299997003132425480573575297151327666658041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P02LogArgument = N3.frac (6299997003132425480573575297151327666658041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6299997003132425480573575297151327666658041 : Int) * 2033403813136092531312791050808226025000000 = (6299997003132425480573575297151327666658041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082P02U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P02AtanArgument_exact : q11EdgeS004G018082P02U / q11EdgeS004G018082Y = q11EdgeS004G018082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P02U = N3.frac (2268581257333614053429) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2268581257333614053429 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (2268581257333614053429 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P02U / q11EdgeS004G018082Y) = N3.frac (2268581257333614053429) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P02AtanArgument = N3.frac (2268581257333614053429) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2268581257333614053429 : Int) * 1074027970775000000000 = (2268581257333614053429 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P02U / q11EdgeS004G018082Y) = q11EdgeS004G018082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P02LogK : Int := 2
def q11EdgeS004G018082P02LogDown : Rat := ((212910241781 : Rat) / 274877906944)
def q11EdgeS004G018082P02LogUp : Rat := ((851640967125 : Rat) / 1099511627776)
def q11EdgeS004G018082P02LogY : Rat := ((-61967665163 : Rat) / 487788148725)
theorem q11EdgeS004G018082P02LogK_exact : logRed q11EdgeS004G018082P02LogArgument = q11EdgeS004G018082P02LogK := by
  have hBridge1 : q11EdgeS004G018082P02LogArgument = N3.frac (6299997003132425480573575297151327666658041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (849324162124769439388963509912715520679561 : Int) * 6299997003132425480573575297151327666658041 + (-2631420105297053024396652354713715116469125 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P02LogArgument.num = (6299997003132425480573575297151327666658041 : Int) ∧ q11EdgeS004G018082P02LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (849324162124769439388963509912715520679561) (-2631420105297053024396652354713715116469125) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6299997003132425480573575297151327666658041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6299997003132425480573575297151327666658041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6299997003132425480573575297151327666658041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6299997003132425480573575297151327666658041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (6299997003132425480573575297151327666658041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P02LogArgument / pow2z (2 : Int)) = N3.frac (6299997003132425480573575297151327666658041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8133615252544370125251164203232904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8133615252544370125251164203232904099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6299997003132425480573575297151327666658041 : Int) * 3 ≤ (4 : Int) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13634470000780204059283930921477633400025877 rfl
  have hBridge42 : (q11EdgeS004G018082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8133615252544370125251164203232904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8133615252544370125251164203232904099999999 rfl
  have hInt45 : (2 : Int) * 8133615252544370125251164203232904100000000 ≤ (6299997003132425480573575297151327666658041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2632760504308536191218397484988174799974123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6299997003132425480573575297151327666658041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G018082P02LogDown_exact : rdn (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK) = q11EdgeS004G018082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogArgument = N3.frac (6299997003132425480573575297151327666658041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6299997003132425480573575297151327666658041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (6299997003132425480573575297151327666658041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK) = N3.frac (6299997003132425480573575297151327666658041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8133615252544370125251164203232904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (851640967124 : Int) * 8133615252544370125251164203232904100000000 ≤ (6299997003132425480573575297151327666658041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6650035842156345654759843423581773469346816 rfl
  have hInt18 : (6299997003132425480573575297151327666658041 : Int) * 1099511627776 < ((851640967124 : Int)+1) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1483579410388024470491320779651130630653183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK)) = N3.frac (851640967124) 1099511627776 := root129_rdn_cert (851640967124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P02LogDown = N3.frac (212910241781) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (851640967124 : Int) * 274877906944 = (212910241781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK)) = q11EdgeS004G018082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P02LogUp_exact : rup (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK) = q11EdgeS004G018082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogArgument = N3.frac (6299997003132425480573575297151327666658041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6299997003132425480573575297151327666658041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (6299997003132425480573575297151327666658041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK) = N3.frac (6299997003132425480573575297151327666658041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8133615252544370125251164203232904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((851640967125 : Int)-1) * 8133615252544370125251164203232904100000000 < (6299997003132425480573575297151327666658041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6650035842156345654759843423581773469346815 rfl
  have hInt18 : (6299997003132425480573575297151327666658041 : Int) * 1099511627776 ≤ (851640967125 : Int) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1483579410388024470491320779651130630653184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK)) = N3.frac (851640967125) 1099511627776 := root129_rup_cert (851640967125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P02LogUp = N3.frac (851640967125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (851640967125 : Int) * 1099511627776 = (851640967125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P02LogArgument / pow2z q11EdgeS004G018082P02LogK)) = q11EdgeS004G018082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P02LogY_exact : logCoordinate q11EdgeS004G018082P02LogDown = q11EdgeS004G018082P02LogY := by
  have hBridge1 : q11EdgeS004G018082P02LogDown = N3.frac (212910241781) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((212910241781 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-61967665163 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P02LogDown - (1 : Rat)) = N3.frac (-61967665163) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((212910241781 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (487788148725 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P02LogDown + (1 : Rat)) = N3.frac (487788148725) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-61967665163 : Int) * 274877906944 * (487788148725 : Int) = (-61967665163 : Int) * 274877906944 * (487788148725 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P02LogDown - (1 : Rat)) / (q11EdgeS004G018082P02LogDown + (1 : Rat))) = N3.frac (-61967665163) (487788148725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P02LogDown = ((q11EdgeS004G018082P02LogDown - (1 : Rat)) / (q11EdgeS004G018082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P02LogDown = N3.frac (-61967665163) (487788148725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt23 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-61967665163 : Int) * 487788148725 = (-61967665163 : Int) * 487788148725 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P02LogDown = q11EdgeS004G018082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P02LogH0 : Rat := ((2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484 : Rat) / 2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375)
def q11EdgeS004G018082P02LogH1 : Rat := ((3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661 : Rat) / 9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375)
def q11EdgeS004G018082P02LogH2 : Rat := ((7772936356062867889148123429349789519567907603584316800671633995696544 : Rat) / 38416202154730225871882289273181800060480839407131252991320788818359375)
def q11EdgeS004G018082P02LogH3 : Rat := ((23358365380563670072899222276377574862373584901 : Rat) / 161455163611760684567315481096543314839590234375)
def q11EdgeS004G018082P02LogH4 : Rat := ((32739135581900902033716 : Rat) / 290812228711354434486875)
def q11EdgeS004G018082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P02LogP1 : Rat := ((3839991525753683816569 : Rat) / 237937278036562719125625)
def q11EdgeS004G018082P02LogP2 : Rat := ((14745534917860104561877268450808014038931761 : Rat) / 56614148279448551731396337527359344164531640625)
def q11EdgeS004G018082P02LogP3 : Rat := ((56622729127287843687466808469869720616948540346078947182232148009 : Rat) / 13470616339970338942088594939946864956272502129773296503450146728515625)
def q11EdgeS004G018082P02LogP4 : Rat := ((217430800013831600588604277877306223662281312366855245355400539943591717380990014561121 : Rat) / 3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625)
def q11EdgeS004G018082P02LogP5 : Rat := ((834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849 : Rat) / 762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625)
def q11EdgeS004G018082P02LogP6 : Rat := ((3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081 : Rat) / 181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625)
theorem q11EdgeS004G018082P02LogH6_exact : hsum (q11EdgeS004G018082P02LogY ^ 2) 6 0 = q11EdgeS004G018082P02LogH6 := by
  have hBridge1 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt2 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge6 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge8 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P02LogH5_exact : hsum (q11EdgeS004G018082P02LogY ^ 2) 5 1 = q11EdgeS004G018082P02LogH5 := by
  have hBridge1 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt2 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge6 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge8 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3839991525753683816569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 237937278036562719125625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH6)) = q11EdgeS004G018082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 5 0 q11EdgeS004G018082P02LogH6 q11EdgeS004G018082P02LogH5 q11EdgeS004G018082P02LogH6_exact hBridge32
theorem q11EdgeS004G018082P02LogH4_exact : hsum (q11EdgeS004G018082P02LogY ^ 2) 4 2 = q11EdgeS004G018082P02LogH4 := by
  have hBridge1 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt2 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge6 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge8 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogH4 = N3.frac (32739135581900902033716) (290812228711354434486875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2617310058402189910381875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3839991525753683816569 : Int) * (1 : Int) * (2617310058402189910381875 : Int) = (3839991525753683816569 : Int) * 237937278036562719125625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH5) = N3.frac (3839991525753683816569) (2617310058402189910381875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2617310058402189910381875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290812228711354434486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2617310058402189910381875 + (3839991525753683816569 : Int) * 9) * (290812228711354434486875 : Int) = (32739135581900902033716 : Int) * 9 * 2617310058402189910381875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH5)) = N3.frac (32739135581900902033716) (290812228711354434486875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290812228711354434486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290812228711354434486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32739135581900902033716 : Int) * 290812228711354434486875 = (32739135581900902033716 : Int) * 290812228711354434486875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH5)) = q11EdgeS004G018082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 4 1 q11EdgeS004G018082P02LogH5 q11EdgeS004G018082P02LogH4 q11EdgeS004G018082P02LogH5_exact hBridge32
theorem q11EdgeS004G018082P02LogH3_exact : hsum (q11EdgeS004G018082P02LogY ^ 2) 3 3 = q11EdgeS004G018082P02LogH3 := by
  have hBridge1 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt2 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge6 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge8 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogH3 = N3.frac (23358365380563670072899222276377574862373584901) (161455163611760684567315481096543314839590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P02LogH4 = N3.frac (32739135581900902033716) (290812228711354434486875) := rfl
  have hInt19 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290812228711354434486875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23065023373108669223902211585220473548512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3839991525753683816569 : Int) * (32739135581900902033716 : Int) * (23065023373108669223902211585220473548512890625 : Int) = (41906001065000121285287241593871616265813468 : Int) * 237937278036562719125625 * 290812228711354434486875 := rfl
  have hBridge23 : ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH4) = N3.frac (41906001065000121285287241593871616265813468) (23065023373108669223902211585220473548512890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23065023373108669223902211585220473548512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161455163611760684567315481096543314839590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23065023373108669223902211585220473548512890625 + (41906001065000121285287241593871616265813468 : Int) * 7) * (161455163611760684567315481096543314839590234375 : Int) = (23358365380563670072899222276377574862373584901 : Int) * 7 * 23065023373108669223902211585220473548512890625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH4)) = N3.frac (23358365380563670072899222276377574862373584901) (161455163611760684567315481096543314839590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161455163611760684567315481096543314839590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161455163611760684567315481096543314839590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23358365380563670072899222276377574862373584901 : Int) * 161455163611760684567315481096543314839590234375 = (23358365380563670072899222276377574862373584901 : Int) * 161455163611760684567315481096543314839590234375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH4)) = q11EdgeS004G018082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 3 2 q11EdgeS004G018082P02LogH4 q11EdgeS004G018082P02LogH3 q11EdgeS004G018082P02LogH4_exact hBridge32
theorem q11EdgeS004G018082P02LogH2_exact : hsum (q11EdgeS004G018082P02LogY ^ 2) 2 4 = q11EdgeS004G018082P02LogH2 := by
  have hBridge1 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt2 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge6 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge8 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogH2 = N3.frac (7772936356062867889148123429349789519567907603584316800671633995696544) (38416202154730225871882289273181800060480839407131252991320788818359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P02LogH3 = N3.frac (23358365380563670072899222276377574862373584901) (161455163611760684567315481096543314839590234375) := rfl
  have hInt19 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161455163611760684567315481096543314839590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3839991525753683816569 : Int) * (23358365380563670072899222276377574862373584901 : Int) * (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) = (89695925116822714771665574713429507471739722158066202407476232024669 : Int) * 237937278036562719125625 * 161455163611760684567315481096543314839590234375 := rfl
  have hBridge23 : ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH3) = N3.frac (89695925116822714771665574713429507471739722158066202407476232024669) (38416202154730225871882289273181800060480839407131252991320788818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38416202154730225871882289273181800060480839407131252991320788818359375 + (89695925116822714771665574713429507471739722158066202407476232024669 : Int) * 5) * (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) = (7772936356062867889148123429349789519567907603584316800671633995696544 : Int) * 5 * 38416202154730225871882289273181800060480839407131252991320788818359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH3)) = N3.frac (7772936356062867889148123429349789519567907603584316800671633995696544) (38416202154730225871882289273181800060480839407131252991320788818359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7772936356062867889148123429349789519567907603584316800671633995696544 : Int) * 38416202154730225871882289273181800060480839407131252991320788818359375 = (7772936356062867889148123429349789519567907603584316800671633995696544 : Int) * 38416202154730225871882289273181800060480839407131252991320788818359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH3)) = q11EdgeS004G018082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 2 3 q11EdgeS004G018082P02LogH3 q11EdgeS004G018082P02LogH2 q11EdgeS004G018082P02LogH3_exact hBridge32
theorem q11EdgeS004G018082P02LogH1_exact : hsum (q11EdgeS004G018082P02LogY ^ 2) 1 5 = q11EdgeS004G018082P02LogH1 := by
  have hBridge1 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt2 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge6 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge8 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogH1 = N3.frac (3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661) (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P02LogH2 = N3.frac (7772936356062867889148123429349789519567907603584316800671633995696544) (38416202154730225871882289273181800060480839407131252991320788818359375) := rfl
  have hInt19 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38416202154730225871882289273181800060480839407131252991320788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3839991525753683816569 : Int) * (7772936356062867889148123429349789519567907603584316800671633995696544 : Int) * (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) = (29848009737504131400308831231553922500071224854951613647933171441899200164203658603483237536 : Int) * 237937278036562719125625 * 38416202154730225871882289273181800060480839407131252991320788818359375 := rfl
  have hBridge23 : ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH2) = N3.frac (29848009737504131400308831231553922500071224854951613647933171441899200164203658603483237536) (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 + (29848009737504131400308831231553922500071224854951613647933171441899200164203658603483237536 : Int) * 3) * (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) = (3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661 : Int) * 3 * 9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH2)) = N3.frac (3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661) (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661 : Int) * 9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 = (3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661 : Int) * 9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH2)) = q11EdgeS004G018082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 1 4 q11EdgeS004G018082P02LogH2 q11EdgeS004G018082P02LogH1 q11EdgeS004G018082P02LogH2_exact hBridge32
theorem q11EdgeS004G018082P02LogH0_exact : hsum (q11EdgeS004G018082P02LogY ^ 2) 0 6 = q11EdgeS004G018082P02LogH0 := by
  have hBridge1 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt2 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge6 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge8 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P02LogH0 = N3.frac (2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484) (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P02LogH1 = N3.frac (3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661) (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375) := rfl
  have hInt19 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3839991525753683816569 : Int) * (3076730200803785990579468768270761480652844318573935511717665893446466270410850313419157065661 : Int) * (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) = (11814617898116968152033793086046541292166218613578621610660567035493835970929157455342733764668428656111245412737109 : Int) * 237937278036562719125625 * 9140646573198845577537479811117622674458319281156951694209198166013701210739939964447021484375 := rfl
  have hBridge23 : ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH1) = N3.frac (11814617898116968152033793086046541292166218613578621610660567035493835970929157455342733764668428656111245412737109) (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 + (11814617898116968152033793086046541292166218613578621610660567035493835970929157455342733764668428656111245412737109 : Int) * 1) * (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) = (2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484 : Int) * 1 * 2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH1)) = N3.frac (2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484) (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484 : Int) * 2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 = (2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484 : Int) * 2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P02LogY ^ 2) * q11EdgeS004G018082P02LogH1)) = q11EdgeS004G018082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 0 5 q11EdgeS004G018082P02LogH1 q11EdgeS004G018082P02LogH0 q11EdgeS004G018082P02LogH1_exact hBridge32
theorem q11EdgeS004G018082P02LogP0_exact : (q11EdgeS004G018082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P02LogP0 := by
  have hBridge1 : q11EdgeS004G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P02LogP1_exact : (q11EdgeS004G018082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P02LogP1 := by
  have hBridge1 : q11EdgeS004G018082P02LogP1 = N3.frac (3839991525753683816569) (237937278036562719125625) := rfl
  have hBridge2 : q11EdgeS004G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt4 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge8 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge10 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3839991525753683816569 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 1 * 237937278036562719125625 := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogP0 * (q11EdgeS004G018082P02LogY ^ 2)) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3839991525753683816569 : Int) * 237937278036562719125625 = (3839991525753683816569 : Int) * 237937278036562719125625 := rfl
  have hBridge19 : (q11EdgeS004G018082P02LogP0 * (q11EdgeS004G018082P02LogY ^ 2)) = q11EdgeS004G018082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 0 q11EdgeS004G018082P02LogP0 q11EdgeS004G018082P02LogP1 q11EdgeS004G018082P02LogP0_exact hBridge19
theorem q11EdgeS004G018082P02LogP2_exact : (q11EdgeS004G018082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P02LogP2 := by
  have hBridge1 : q11EdgeS004G018082P02LogP2 = N3.frac (14745534917860104561877268450808014038931761) (56614148279448551731396337527359344164531640625) := rfl
  have hBridge2 : q11EdgeS004G018082P02LogP1 = N3.frac (3839991525753683816569) (237937278036562719125625) := rfl
  have hBridge3 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt4 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge8 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge10 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge9.trans hBridge8
  have hInt11 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56614148279448551731396337527359344164531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3839991525753683816569 : Int) * (3839991525753683816569 : Int) * (56614148279448551731396337527359344164531640625 : Int) = (14745534917860104561877268450808014038931761 : Int) * 237937278036562719125625 * 237937278036562719125625 := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogP1 * (q11EdgeS004G018082P02LogY ^ 2)) = N3.frac (14745534917860104561877268450808014038931761) (56614148279448551731396337527359344164531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56614148279448551731396337527359344164531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56614148279448551731396337527359344164531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14745534917860104561877268450808014038931761 : Int) * 56614148279448551731396337527359344164531640625 = (14745534917860104561877268450808014038931761 : Int) * 56614148279448551731396337527359344164531640625 := rfl
  have hBridge19 : (q11EdgeS004G018082P02LogP1 * (q11EdgeS004G018082P02LogY ^ 2)) = q11EdgeS004G018082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 1 q11EdgeS004G018082P02LogP1 q11EdgeS004G018082P02LogP2 q11EdgeS004G018082P02LogP1_exact hBridge19
theorem q11EdgeS004G018082P02LogP3_exact : (q11EdgeS004G018082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P02LogP3 := by
  have hBridge1 : q11EdgeS004G018082P02LogP3 = N3.frac (56622729127287843687466808469869720616948540346078947182232148009) (13470616339970338942088594939946864956272502129773296503450146728515625) := rfl
  have hBridge2 : q11EdgeS004G018082P02LogP2 = N3.frac (14745534917860104561877268450808014038931761) (56614148279448551731396337527359344164531640625) := rfl
  have hBridge3 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt4 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge8 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge10 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge9.trans hBridge8
  have hInt11 : (56614148279448551731396337527359344164531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13470616339970338942088594939946864956272502129773296503450146728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14745534917860104561877268450808014038931761 : Int) * (3839991525753683816569 : Int) * (13470616339970338942088594939946864956272502129773296503450146728515625 : Int) = (56622729127287843687466808469869720616948540346078947182232148009 : Int) * 56614148279448551731396337527359344164531640625 * 237937278036562719125625 := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogP2 * (q11EdgeS004G018082P02LogY ^ 2)) = N3.frac (56622729127287843687466808469869720616948540346078947182232148009) (13470616339970338942088594939946864956272502129773296503450146728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13470616339970338942088594939946864956272502129773296503450146728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13470616339970338942088594939946864956272502129773296503450146728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56622729127287843687466808469869720616948540346078947182232148009 : Int) * 13470616339970338942088594939946864956272502129773296503450146728515625 = (56622729127287843687466808469869720616948540346078947182232148009 : Int) * 13470616339970338942088594939946864956272502129773296503450146728515625 := rfl
  have hBridge19 : (q11EdgeS004G018082P02LogP2 * (q11EdgeS004G018082P02LogY ^ 2)) = q11EdgeS004G018082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 2 q11EdgeS004G018082P02LogP2 q11EdgeS004G018082P02LogP3 q11EdgeS004G018082P02LogP2_exact hBridge19
theorem q11EdgeS004G018082P02LogP4_exact : (q11EdgeS004G018082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P02LogP4 := by
  have hBridge1 : q11EdgeS004G018082P02LogP4 = N3.frac (217430800013831600588604277877306223662281312366855245355400539943591717380990014561121) (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625) := rfl
  have hBridge2 : q11EdgeS004G018082P02LogP3 = N3.frac (56622729127287843687466808469869720616948540346078947182232148009) (13470616339970338942088594939946864956272502129773296503450146728515625) := rfl
  have hBridge3 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt4 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge8 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge10 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge9.trans hBridge8
  have hInt11 : (13470616339970338942088594939946864956272502129773296503450146728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56622729127287843687466808469869720616948540346078947182232148009 : Int) * (3839991525753683816569 : Int) * (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 : Int) = (217430800013831600588604277877306223662281312366855245355400539943591717380990014561121 : Int) * 13470616339970338942088594939946864956272502129773296503450146728515625 * 237937278036562719125625 := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogP3 * (q11EdgeS004G018082P02LogY ^ 2)) = N3.frac (217430800013831600588604277877306223662281312366855245355400539943591717380990014561121) (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217430800013831600588604277877306223662281312366855245355400539943591717380990014561121 : Int) * 3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 = (217430800013831600588604277877306223662281312366855245355400539943591717380990014561121 : Int) * 3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 := rfl
  have hBridge19 : (q11EdgeS004G018082P02LogP3 * (q11EdgeS004G018082P02LogY ^ 2)) = q11EdgeS004G018082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 3 q11EdgeS004G018082P02LogP3 q11EdgeS004G018082P02LogP4 q11EdgeS004G018082P02LogP3_exact hBridge19
theorem q11EdgeS004G018082P02LogP5_exact : (q11EdgeS004G018082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P02LogP5 := by
  have hBridge1 : q11EdgeS004G018082P02LogP5 = N3.frac (834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849) (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625) := rfl
  have hBridge2 : q11EdgeS004G018082P02LogP4 = N3.frac (217430800013831600588604277877306223662281312366855245355400539943591717380990014561121) (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625) := rfl
  have hBridge3 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt4 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge8 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge10 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge9.trans hBridge8
  have hInt11 : (3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217430800013831600588604277877306223662281312366855245355400539943591717380990014561121 : Int) * (3839991525753683816569 : Int) * (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 : Int) = (834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849 : Int) * 3205161785407387410305350063638646911823047020665424620047381175095713411558160766754150390625 * 237937278036562719125625 := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogP4 * (q11EdgeS004G018082P02LogY ^ 2)) = N3.frac (834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849) (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849 : Int) * 762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 = (834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849 : Int) * 762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 := rfl
  have hBridge19 : (q11EdgeS004G018082P02LogP4 * (q11EdgeS004G018082P02LogY ^ 2)) = q11EdgeS004G018082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 4 q11EdgeS004G018082P02LogP4 q11EdgeS004G018082P02LogP5 q11EdgeS004G018082P02LogP4_exact hBridge19
theorem q11EdgeS004G018082P02LogP6_exact : (q11EdgeS004G018082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P02LogP6 := by
  have hBridge1 : q11EdgeS004G018082P02LogP6 = N3.frac (3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081) (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625) := rfl
  have hBridge2 : q11EdgeS004G018082P02LogP5 = N3.frac (834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849) (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625) := rfl
  have hBridge3 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hInt4 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge8 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge10 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge9.trans hBridge8
  have hInt11 : (762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (834932429490957304231501017348478187692323070217126749100511206339631362563566389553933001721629558803013849 : Int) * (3839991525753683816569 : Int) * (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 : Int) = (3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081 : Int) * 762627470886643311611561198678241683795343392084949747046405503200283571098609139220606820746599707889652252197265625 * 237937278036562719125625 := rfl
  have hBridge15 : (q11EdgeS004G018082P02LogP5 * (q11EdgeS004G018082P02LogY ^ 2)) = N3.frac (3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081) (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081 : Int) * 181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 = (3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081 : Int) * 181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 := rfl
  have hBridge19 : (q11EdgeS004G018082P02LogP5 * (q11EdgeS004G018082P02LogY ^ 2)) = q11EdgeS004G018082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02LogY ^ 2) 5 q11EdgeS004G018082P02LogP5 q11EdgeS004G018082P02LogP6 q11EdgeS004G018082P02LogP5_exact hBridge19
def q11EdgeS004G018082P02LogPositive : QI := ⟨((1243369545073 : Rat) / 1099511627776), ((621684772543 : Rat) / 549755813888)⟩
theorem q11EdgeS004G018082P02LogPositive_exact : logPos q11EdgeS004G018082P02LogArgument q11EdgeS004G018082P02LogK = q11EdgeS004G018082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P02LogArgument q11EdgeS004G018082P02LogK q11EdgeS004G018082P02LogDown q11EdgeS004G018082P02LogUp q11EdgeS004G018082P02LogY q11EdgeS004G018082P02LogH0 q11EdgeS004G018082P02LogP6 q11EdgeS004G018082P02LogPositive
    q11EdgeS004G018082P02LogDown_exact q11EdgeS004G018082P02LogUp_exact q11EdgeS004G018082P02LogY_exact q11EdgeS004G018082P02LogH0_exact q11EdgeS004G018082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P02LogDown = N3.frac (212910241781) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082P02LogUp = N3.frac (851640967125) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P02LogY = N3.frac (-61967665163) (487788148725) := rfl
  have hBridge7 : q11EdgeS004G018082P02LogH0 = N3.frac (2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484) (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375) := rfl
  have hBridge8 : q11EdgeS004G018082P02LogP6 = N3.frac (3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081) (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (212910241781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212910241780 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (487788148725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487788148724 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-61967665163 : Int) * 1 < (0 : Int) * 487788148725 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61967665162 rfl
  have hBridge16 : q11EdgeS004G018082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082P02LogY) = N3.frac (61967665163) (487788148725) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-61967665163) (487788148725))
  have hInt18 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-61967665163 : Int) * (2186715183019284930896115730057328380264071447892879752076335520606672909103999665602999222560526854859934335012346484 : Int) * (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 : Int) = (-135505634268187311969462093097489819862541117002134574368488813556997593454819785622150624312180043642829910136212154391452336892 : Int) * 487788148725 * 2174900565121167962744081936971281838971905229279301130465674953571179073133070508147656488795858426203823089599609375 := rfl
  have hBridge22 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0) = N3.frac (-135505634268187311969462093097489819862541117002134574368488813556997593454819785622150624312180043642829910136212154391452336892) (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-135505634268187311969462093097489819862541117002134574368488813556997593454819785622150624312180043642829910136212154391452336892 : Int) * (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 : Int) = (-271011268536374623938924186194979639725082234004269148736977627113995186909639571244301248624360087285659820272424308782904673784 : Int) * 1 * 1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) = N3.frac (-271011268536374623938924186194979639725082234004269148736977627113995186909639571244301248624360087285659820272424308782904673784) (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88512820230690523561852741896919103159987536623105598916132692375115105175769063273436107835873892361060558938790609949488351497713251411914825439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61967665163 : Int) * (3206133453822211172421782735573659552656687218359745000659776269283003677651304843439389761375887953195142538214288813974082664081 : Int) * (88512820230690523561852741896919103159987536623105598916132692375115105175769063273436107835873892361060558938790609949488351497713251411914825439453125 : Int) = (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203 : Int) * 487788148725 * 181457504578675890137274761229735539348178813470629793059109120476746378081592788442004819304097561561889008435729928463912069797515869140625 := rfl
  have hBridge32 : ((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) = N3.frac (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203) (88512820230690523561852741896919103159987536623105598916132692375115105175769063273436107835873892361060558938790609949488351497713251411914825439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (487788148725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-61967665163 : Int) * (-61967665163 : Int) * (237937278036562719125625 : Int) = (3839991525753683816569 : Int) * 487788148725 * 487788148725 := rfl
  have hBridge37 : (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) = N3.frac (3839991525753683816569) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082P02LogY ^ 2) = (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogY) := pow_two q11EdgeS004G018082P02LogY
  have hBridge39 : (q11EdgeS004G018082P02LogY ^ 2) = N3.frac (3839991525753683816569) (237937278036562719125625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 237937278036562719125625 - (3839991525753683816569 : Int) * 1) * (237937278036562719125625 : Int) = (234097286510809035309056 : Int) * 1 * 237937278036562719125625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2)) = N3.frac (234097286510809035309056) (237937278036562719125625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (88512820230690523561852741896919103159987536623105598916132692375115105175769063273436107835873892361060558938790609949488351497713251411914825439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (237937278036562719125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87084340917103596894470106816828356052711071414191154262646522218876900069016419495033496827632512874483072672286509013748073103360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (234097286510809035309056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203 : Int) * 237937278036562719125625 * (87084340917103596894470106816828356052711071414191154262646522218876900069016419495033496827632512874483072672286509013748073103360000000000000000000000 : Int) = (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203 : Int) * 88512820230690523561852741896919103159987536623105598916132692375115105175769063273436107835873892361060558938790609949488351497713251411914825439453125 * (234097286510809035309056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))) = N3.frac (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203) (87084340917103596894470106816828356052711071414191154262646522218876900069016419495033496827632512874483072672286509013748073103360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (87084340917103596894470106816828356052711071414191154262646522218876900069016419495033496827632512874483072672286509013748073103360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203 : Int) * (43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 : Int) = (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203 : Int) * 1 * 87084340917103596894470106816828356052711071414191154262646522218876900069016419495033496827632512874483072672286509013748073103360000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2)))) = N3.frac (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203) (43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G018082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((851640967125 : Int) * 274877906944 - (212910241781 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G018082P02LogUp - q11EdgeS004G018082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (851640967124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (212910241781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (851640967124 : Int) = (1 : Int) * 1099511627776 * (212910241781 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082P02LogUp - q11EdgeS004G018082P02LogDown) / q11EdgeS004G018082P02LogDown) = N3.frac (1) (851640967124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-271011268536374623938924186194979639725082234004269148736977627113995186909639571244301248624360087285659820272424308782904673784 : Int) * 43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 - (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203 : Int) * 1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875) * (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 : Int) = (-171296106964246859939017877474439213285770683062750369864619264106564899294893253399194067148141572263751154771622943340200846073688975630144366305364467 : Int) * 1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 * 43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) = N3.frac (-171296106964246859939017877474439213285770683062750369864619264106564899294893253399194067148141572263751154771622943340200846073688975630144366305364467) (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-171296106964246859939017877474439213285770683062750369864619264106564899294893253399194067148141572263751154771622943340200846073688975630144366305364467 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000) * (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 : Int) = (758282779850969318763093830897037046030819838219064955658797430001974412559686074013309604861289767364571936439449675189380090188439679483301773278688781 : Int) * 670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) + ((q11EdgeS004G018082P02LogK : Rat) * L2.lo)) = N3.frac (758282779850969318763093830897037046030819838219064955658797430001974412559686074013309604861289767364571936439449675189380090188439679483301773278688781) (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-271011268536374623938924186194979639725082234004269148736977627113995186909639571244301248624360087285659820272424308782904673784 : Int) * 43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 + (198676604334347504464910692365562703881585960640138544278948229937422493983593644808292242017991494865402008806120981166522349887854415110203 : Int) * 1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875) * (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) = (-856480534790638102627599871684599819804556758915987611384514984713866469064103202922496914440230856047985083648842807344861599268800436267992251599851073 : Int) * 1060890720321410825856715498984933701722319209076296964391651282760085767599041848744240387616965486165154894393203258514404296875 * 43542170458551798447235053408414178026355535707095577131323261109438450034508209747516748413816256437241536336143254506874036551680000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) = N3.frac (-856480534790638102627599871684599819804556758915987611384514984713866469064103202922496914440230856047985083648842807344861599268800436267992251599851073) (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (851640967124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-856480534790638102627599871684599819804556758915987611384514984713866469064103202922496914440230856047985083648842807344861599268800436267992251599851073 : Int) * 851640967124 + (1 : Int) * 3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000) * (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) = (-856480534786701294448173336105331227972456006626967110371430421212015336025317364246599013259594662108919956809748977597430724788160436267992251599851073 : Int) * 3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 * 851640967124 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) + ((q11EdgeS004G018082P02LogUp - q11EdgeS004G018082P02LogDown) / q11EdgeS004G018082P02LogDown)) = N3.frac (-856480534786701294448173336105331227972456006626967110371430421212015336025317364246599013259594662108919956809748977597430724788160436267992251599851073) (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-856480534786701294448173336105331227972456006626967110371430421212015336025317364246599013259594662108919956809748977597430724788160436267992251599851073 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000) * (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Int) = (3791413899289379599069090700002667045571370798007005300661711801829573942125803055026772868092876300333813078501341818541809153118248900493297047949373887 : Int) * 3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) + ((q11EdgeS004G018082P02LogUp - q11EdgeS004G018082P02LogDown) / q11EdgeS004G018082P02LogDown)) + ((q11EdgeS004G018082P02LogK : Rat) * L2.hi)) = N3.frac (3791413899289379599069090700002667045571370798007005300661711801829573942125803055026772868092876300333813078501341818541809153118248900493297047949373887) (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1243369545073 : Int) * 670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 ≤ (758282779850969318763093830897037046030819838219064955658797430001974412559686074013309604861289767364571936439449675189380090188439679483301773278688781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524761023375720196195447850630462465222905488163327336279010404530819856107976262374412847385132604921143550137516241362955656634187348678402088219181056 rfl
  have hInt115 : (758282779850969318763093830897037046030819838219064955658797430001974412559686074013309604861289767364571936439449675189380090188439679483301773278688781 : Int) * 1099511627776 < ((1243369545073 : Int)+1) * 670549425061697696087419822489578341605875249889271887822378221085352130531426430111757925572770349133519659576606119405860162895872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145788401685977499891971971859115876382969761725944551543367816554532274423450167737345078187637744212376109439089878042904506261684651321597911780818943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) + ((q11EdgeS004G018082P02LogK : Rat) * L2.lo))) = N3.frac (1243369545073) 1099511627776 := root129_rdn_cert (1243369545073 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1243369545086 : Int)-1) * 3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 < (3791413899289379599069090700002667045571370798007005300661711801829573942125803055026772868092876300333813078501341818541809153118248900493297047949373887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360280431583324446723357037701489009931075863671232979695612563818836282670747311736768403238654852583941535626894542160050470161686567911605335398285311 rfl
  have hInt119 : (3791413899289379599069090700002667045571370798007005300661711801829573942125803055026772868092876300333813078501341818541809153118248900493297047949373887 : Int) * 1099511627776 ≤ (1243369545086 : Int) * 3352747125308488480437099112447891708029376249446359439111891105426760652657132150558789627863851745667598297883030597029300814479360000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2992466693725164033713742074746402698098300385775126459416278541607924369986384838822021224625196893083656762256136054869250344317673432088394664601714688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) + ((q11EdgeS004G018082P02LogUp - q11EdgeS004G018082P02LogDown) / q11EdgeS004G018082P02LogDown)) + ((q11EdgeS004G018082P02LogK : Rat) * L2.hi))) = N3.frac (1243369545086) 1099511627776 := root129_rup_cert (1243369545086 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082P02LogPositive.lo = N3.frac (1243369545073) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082P02LogPositive.hi = N3.frac (621684772543) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1243369545073 : Int) * 1099511627776 = (1243369545073 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) + ((q11EdgeS004G018082P02LogK : Rat) * L2.lo))) = q11EdgeS004G018082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1243369545086 : Int) * 549755813888 = (621684772543 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082P02LogY * q11EdgeS004G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P02LogY) * q11EdgeS004G018082P02LogP6) / ((1 : Rat) - (q11EdgeS004G018082P02LogY ^ 2))))) + ((q11EdgeS004G018082P02LogUp - q11EdgeS004G018082P02LogDown) / q11EdgeS004G018082P02LogDown)) + ((q11EdgeS004G018082P02LogK : Rat) * L2.hi))) = q11EdgeS004G018082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082P02LogValue : QI := ⟨((1243369545073 : Rat) / 1099511627776), ((621684772543 : Rat) / 549755813888)⟩
theorem q11EdgeS004G018082P02LogValue_exact : logI q11EdgeS004G018082P02LogArgument = q11EdgeS004G018082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P02LogArgument q11EdgeS004G018082P02LogK q11EdgeS004G018082P02LogPositive q11EdgeS004G018082P02LogValue q11EdgeS004G018082P02LogK_exact q11EdgeS004G018082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P02LogArgument = N3.frac (6299997003132425480573575297151327666658041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (6299997003132425480573575297151327666658041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6299997003132425480573575297151327666658040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P02LogPositive.lo = N3.frac (1243369545073) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082P02LogPositive.hi = N3.frac (621684772543) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G018082P02LogValue.lo = N3.frac (1243369545073) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082P02LogValue.hi = N3.frac (621684772543) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1243369545073 : Int) * 1099511627776 = (1243369545073 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082P02LogPositive.lo = q11EdgeS004G018082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (621684772543 : Int) * 549755813888 = (621684772543 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G018082P02LogPositive.hi = q11EdgeS004G018082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P02AtanMagnitude : Rat := ((2268581257333614053429 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082P02AtanReduced : Rat := ((1074027970775000000000 : Rat) / 2268581257333614053429)
def q11EdgeS004G018082P02AtanRatio : Rat := ((-120525315783614053429 : Rat) / 5611190485442228106858)
def q11EdgeS004G018082P02AtanDown : Rat := ((-23616910973 : Rat) / 1099511627776)
def q11EdgeS004G018082P02AtanUp : Rat := ((-5904227743 : Rat) / 274877906944)
def q11EdgeS004G018082P02AtanIndex : Nat := 2
theorem q11EdgeS004G018082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P02AtanArgument = q11EdgeS004G018082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P02AtanArgument = N3.frac (2268581257333614053429) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (2268581257333614053429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2268581257333614053429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P02AtanMagnitude = N3.frac (2268581257333614053429) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2268581257333614053429 : Int) * 1074027970775000000000 = (2268581257333614053429 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082P02AtanArgument = q11EdgeS004G018082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P02AtanMagnitude = q11EdgeS004G018082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P02AtanMagnitude = N3.frac (2268581257333614053429) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (2268581257333614053429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194553286558614053428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (2268581257333614053429 : Int) = (1074027970775000000000 : Int) * 1 * (2268581257333614053429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P02AtanMagnitude) = N3.frac (1074027970775000000000) (2268581257333614053429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P02AtanReduced = N3.frac (1074027970775000000000) (2268581257333614053429) := rfl
  have hInt14 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 2268581257333614053429 = (1074027970775000000000 : Int) * 2268581257333614053429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P02AtanMagnitude) = q11EdgeS004G018082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P02AtanIndex_exact : atIdx q11EdgeS004G018082P02AtanReduced = q11EdgeS004G018082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P02AtanReduced = N3.frac (1074027970775000000000) (2268581257333614053429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2268581257333614053429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2268581257333614053428 rfl
  have hInt12 : (1 : Int) * 2268581257333614053429 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6323642508866385946571 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2268581257333614053429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2268581257333614053428 rfl
  have hInt24 : (3 : Int) * 2268581257333614053429 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1786479994199157839713 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2268581257333614053429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2268581257333614053428 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1074027970775000000000 : Int) * 8 < (5 : Int) * 2268581257333614053429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750682520468070267144 rfl
  have hBridge37 : q11EdgeS004G018082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G018082P02AtanIndex]
theorem q11EdgeS004G018082P02AtanRatio_exact : (q11EdgeS004G018082P02AtanReduced - (q11EdgeS004G018082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P02AtanReduced * ((q11EdgeS004G018082P02AtanIndex : Rat) / 4)) = q11EdgeS004G018082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P02AtanReduced = N3.frac (1074027970775000000000) (2268581257333614053429) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G018082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4537162514667228106858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 2 - (1 : Int) * 2268581257333614053429) * (4537162514667228106858 : Int) = (-120525315783614053429 : Int) * 2268581257333614053429 * 2 := rfl
  have hBridge16 : (q11EdgeS004G018082P02AtanReduced - ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-120525315783614053429) (4537162514667228106858) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (2268581257333614053429 : Int) = (537013985387500000000 : Int) * 2268581257333614053429 * 2 := rfl
  have hBridge22 : (q11EdgeS004G018082P02AtanReduced * ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (537013985387500000000) (2268581257333614053429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2268581257333614053429 + (537013985387500000000 : Int) * 1) * (2268581257333614053429 : Int) = (2805595242721114053429 : Int) * 1 * 2268581257333614053429 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P02AtanReduced * ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2805595242721114053429) (2268581257333614053429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4537162514667228106858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2268581257333614053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5611190485442228106858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2805595242721114053429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-120525315783614053429 : Int) * 2268581257333614053429 * (5611190485442228106858 : Int) = (-120525315783614053429 : Int) * 4537162514667228106858 * (2805595242721114053429 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P02AtanReduced - ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P02AtanReduced * ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-120525315783614053429) (5611190485442228106858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P02AtanRatio = N3.frac (-120525315783614053429) (5611190485442228106858) := rfl
  have hInt35 : (5611190485442228106858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5611190485442228106858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-120525315783614053429 : Int) * 5611190485442228106858 = (-120525315783614053429 : Int) * 5611190485442228106858 := rfl
  have hBridge38 : ((q11EdgeS004G018082P02AtanReduced - ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P02AtanReduced * ((q11EdgeS004G018082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P02AtanDown_exact : rdn q11EdgeS004G018082P02AtanRatio = q11EdgeS004G018082P02AtanDown := by
  have hBridge1 : q11EdgeS004G018082P02AtanRatio = N3.frac (-120525315783614053429) (5611190485442228106858) := rfl
  have hInt2 : 0 < (5611190485442228106858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-23616910973 : Int) * 5611190485442228106858 ≤ (-120525315783614053429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1775840860554492308930 rfl
  have hInt4 : (-120525315783614053429 : Int) * 1099511627776 < ((-23616910973 : Int)+1) * 5611190485442228106858 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3835349624887735797927 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P02AtanRatio) = N3.frac (-23616910973) 1099511627776 := root129_rdn_cert (-23616910973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23616910973 : Int) * 1099511627776 = (-23616910973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P02AtanRatio) = q11EdgeS004G018082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P02AtanUp_exact : rup q11EdgeS004G018082P02AtanRatio = q11EdgeS004G018082P02AtanUp := by
  have hBridge1 : q11EdgeS004G018082P02AtanRatio = N3.frac (-120525315783614053429) (5611190485442228106858) := rfl
  have hInt2 : 0 < (5611190485442228106858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-23616910972 : Int)-1) * 5611190485442228106858 < (-120525315783614053429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1775840860554492308929 rfl
  have hInt4 : (-120525315783614053429 : Int) * 1099511627776 ≤ (-23616910972 : Int) * 5611190485442228106858 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3835349624887735797928 rfl
  have hBridge5 : (rup q11EdgeS004G018082P02AtanRatio) = N3.frac (-23616910972) 1099511627776 := root129_rup_cert (-23616910972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P02AtanUp = N3.frac (-5904227743) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23616910972 : Int) * 274877906944 = (-5904227743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P02AtanRatio) = q11EdgeS004G018082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P02AtanH0 : Rat := ((8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G018082P02AtanH1 : Rat := ((2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G018082P02AtanH2 : Rat := ((1224021653987446920330713717273088566763790420500942169147921975622923388413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G018082P02AtanH3 : Rat := ((144636761470027156921902510520417123133759294869999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082P02AtanH4 : Rat := ((13293164189405761451507375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P02AtanP1 : Rat := ((557758483906607806729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082P02AtanP2 : Rat := ((311094526369797679736186179435967817679441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082P02AtanP3 : Rat := ((173515611379662577104094372460868125099350417929789555404758489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082P02AtanP4 : Rat := ((96779804337248743923607613017033633661047182665563900553738571344052308562234072481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082P02AtanP5 : Rat := ((53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082P02AtanP6 : Rat := ((30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082P02AtanH6_exact : hsum (-q11EdgeS004G018082P02AtanDown ^ 2) 6 0 = q11EdgeS004G018082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge8 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (-557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P02AtanH5_exact : hsum (-q11EdgeS004G018082P02AtanDown ^ 2) 5 1 = q11EdgeS004G018082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge8 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (-557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-557758483906607806729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH6)) = q11EdgeS004G018082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P02AtanDown ^ 2) 5 0 q11EdgeS004G018082P02AtanH6 q11EdgeS004G018082P02AtanH5 q11EdgeS004G018082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d4f6607da3d1e621 : q11EdgeS004G018082P02AtanH4 = N3.frac (13293164189405761451507375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanH4_exact : hsum (-q11EdgeS004G018082P02AtanDown ^ 2) 4 2 = q11EdgeS004G018082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge8 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (-557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P02AtanH4 = N3.frac (13293164189405761451507375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4f6607da3d1e621
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-557758483906607806729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-557758483906607806729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH5) = N3.frac (-557758483906607806729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-557758483906607806729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293164189405761451507375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH5)) = N3.frac (13293164189405761451507375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293164189405761451507375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293164189405761451507375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH5)) = q11EdgeS004G018082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P02AtanDown ^ 2) 4 1 q11EdgeS004G018082P02AtanH5 q11EdgeS004G018082P02AtanH4 q11EdgeS004G018082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62b430b4598c434b : q11EdgeS004G018082P02AtanH3 = N3.frac (144636761470027156921902510520417123133759294869999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanH3_exact : hsum (-q11EdgeS004G018082P02AtanDown ^ 2) 3 3 = q11EdgeS004G018082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge8 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (-557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P02AtanH3 = N3.frac (144636761470027156921902510520417123133759294869999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62b430b4598c434b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P02AtanH4 = N3.frac (13293164189405761451507375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4f6607da3d1e621
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-557758483906607806729 : Int) * (13293164189405761451507375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7414375104604568608898274070699401739718126375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH4) = N3.frac (-7414375104604568608898274070699401739718126375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7414375104604568608898274070699401739718126375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144636761470027156921902510520417123133759294869999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH4)) = N3.frac (144636761470027156921902510520417123133759294869999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144636761470027156921902510520417123133759294869999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144636761470027156921902510520417123133759294869999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH4)) = q11EdgeS004G018082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P02AtanDown ^ 2) 3 2 q11EdgeS004G018082P02AtanH4 q11EdgeS004G018082P02AtanH3 q11EdgeS004G018082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d8ad4c07a1e0f14 : q11EdgeS004G018082P02AtanH2 = N3.frac (1224021653987446920330713717273088566763790420500942169147921975622923388413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanH2_exact : hsum (-q11EdgeS004G018082P02AtanDown ^ 2) 2 4 = q11EdgeS004G018082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge8 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (-557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P02AtanH2 = N3.frac (1224021653987446920330713717273088566763790420500942169147921975622923388413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d8ad4c07a1e0f14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P02AtanH3 = N3.frac (144636761470027156921902510520417123133759294869999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62b430b4598c434b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-557758483906607806729 : Int) * (144636761470027156921902510520417123133759294869999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-80672380794684014102290148350792940931184006772353766070224374572423271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH3) = N3.frac (-80672380794684014102290148350792940931184006772353766070224374572423271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-80672380794684014102290148350792940931184006772353766070224374572423271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224021653987446920330713717273088566763790420500942169147921975622923388413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH3)) = N3.frac (1224021653987446920330713717273088566763790420500942169147921975622923388413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224021653987446920330713717273088566763790420500942169147921975622923388413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224021653987446920330713717273088566763790420500942169147921975622923388413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH3)) = q11EdgeS004G018082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P02AtanDown ^ 2) 2 3 q11EdgeS004G018082P02AtanH3 q11EdgeS004G018082P02AtanH2 q11EdgeS004G018082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e8067303fd4c7dd : q11EdgeS004G018082P02AtanH1 = N3.frac (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanH1_exact : hsum (-q11EdgeS004G018082P02AtanDown ^ 2) 1 5 = q11EdgeS004G018082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge8 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (-557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P02AtanH1 = N3.frac (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e8067303fd4c7dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P02AtanH2 = N3.frac (1224021653987446920330713717273088566763790420500942169147921975622923388413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d8ad4c07a1e0f14
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-557758483906607806729 : Int) * (1224021653987446920330713717273088566763790420500942169147921975622923388413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-682708461996896882437042930992862738274965392518023722879654181175070002233973834183306902031077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH2) = N3.frac (-682708461996896882437042930992862738274965392518023722879654181175070002233973834183306902031077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-682708461996896882437042930992862738274965392518023722879654181175070002233973834183306902031077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH2)) = N3.frac (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH2)) = q11EdgeS004G018082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P02AtanDown ^ 2) 1 4 q11EdgeS004G018082P02AtanH2 q11EdgeS004G018082P02AtanH1 q11EdgeS004G018082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c658a4ca364ee327 : q11EdgeS004G018082P02AtanH0 = N3.frac (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanH0_exact : hsum (-q11EdgeS004G018082P02AtanDown ^ 2) 0 6 = q11EdgeS004G018082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge8 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (-557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P02AtanH0 = N3.frac (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c658a4ca364ee327
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P02AtanH1 = N3.frac (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e8067303fd4c7dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-557758483906607806729 : Int) * (2466382318026654248283813027694839829627848757929415925565953402853488713274405861442337903509714203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1375645662436611690989616875181308791652743050426001242444621706093602268570370148472052027007798404831880073927450271987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH1) = N3.frac (-1375645662436611690989616875181308791652743050426001242444621706093602268570370148472052027007798404831880073927450271987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1375645662436611690989616875181308791652743050426001242444621706093602268570370148472052027007798404831880073927450271987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH1)) = N3.frac (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P02AtanDown ^ 2)) * q11EdgeS004G018082P02AtanH1)) = q11EdgeS004G018082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P02AtanDown ^ 2) 0 5 q11EdgeS004G018082P02AtanH1 q11EdgeS004G018082P02AtanH0 q11EdgeS004G018082P02AtanH1_exact hBridge33
theorem q11EdgeS004G018082P02AtanP0_exact : (q11EdgeS004G018082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_715f1579e6084ea5 : q11EdgeS004G018082P02AtanP1 = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanP1_exact : (q11EdgeS004G018082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P02AtanP1 = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_715f1579e6084ea5
  have hBridge2 : q11EdgeS004G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge10 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (557758483906607806729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02AtanP0 * (q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (557758483906607806729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (557758483906607806729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P02AtanP0 * (q11EdgeS004G018082P02AtanDown ^ 2)) = q11EdgeS004G018082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02AtanDown ^ 2) 0 q11EdgeS004G018082P02AtanP0 q11EdgeS004G018082P02AtanP1 q11EdgeS004G018082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7dfe00bf970474d3 : q11EdgeS004G018082P02AtanP2 = N3.frac (311094526369797679736186179435967817679441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanP2_exact : (q11EdgeS004G018082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P02AtanP2 = N3.frac (311094526369797679736186179435967817679441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7dfe00bf970474d3
  have hBridge2 : q11EdgeS004G018082P02AtanP1 = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_715f1579e6084ea5
  have hBridge3 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge10 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (557758483906607806729 : Int) * (557758483906607806729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (311094526369797679736186179435967817679441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02AtanP1 * (q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (311094526369797679736186179435967817679441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311094526369797679736186179435967817679441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (311094526369797679736186179435967817679441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P02AtanP1 * (q11EdgeS004G018082P02AtanDown ^ 2)) = q11EdgeS004G018082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02AtanDown ^ 2) 1 q11EdgeS004G018082P02AtanP1 q11EdgeS004G018082P02AtanP2 q11EdgeS004G018082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e987f24ec3df13d : q11EdgeS004G018082P02AtanP3 = N3.frac (173515611379662577104094372460868125099350417929789555404758489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanP3_exact : (q11EdgeS004G018082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P02AtanP3 = N3.frac (173515611379662577104094372460868125099350417929789555404758489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e987f24ec3df13d
  have hBridge2 : q11EdgeS004G018082P02AtanP2 = N3.frac (311094526369797679736186179435967817679441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7dfe00bf970474d3
  have hBridge3 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge10 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311094526369797679736186179435967817679441 : Int) * (557758483906607806729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (173515611379662577104094372460868125099350417929789555404758489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02AtanP2 * (q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (173515611379662577104094372460868125099350417929789555404758489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173515611379662577104094372460868125099350417929789555404758489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (173515611379662577104094372460868125099350417929789555404758489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P02AtanP2 * (q11EdgeS004G018082P02AtanDown ^ 2)) = q11EdgeS004G018082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02AtanDown ^ 2) 2 q11EdgeS004G018082P02AtanP2 q11EdgeS004G018082P02AtanP3 q11EdgeS004G018082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83031e3d9c0941be : q11EdgeS004G018082P02AtanP4 = N3.frac (96779804337248743923607613017033633661047182665563900553738571344052308562234072481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanP4_exact : (q11EdgeS004G018082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P02AtanP4 = N3.frac (96779804337248743923607613017033633661047182665563900553738571344052308562234072481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83031e3d9c0941be
  have hBridge2 : q11EdgeS004G018082P02AtanP3 = N3.frac (173515611379662577104094372460868125099350417929789555404758489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e987f24ec3df13d
  have hBridge3 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge10 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173515611379662577104094372460868125099350417929789555404758489 : Int) * (557758483906607806729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (96779804337248743923607613017033633661047182665563900553738571344052308562234072481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02AtanP3 * (q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (96779804337248743923607613017033633661047182665563900553738571344052308562234072481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96779804337248743923607613017033633661047182665563900553738571344052308562234072481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (96779804337248743923607613017033633661047182665563900553738571344052308562234072481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P02AtanP3 * (q11EdgeS004G018082P02AtanDown ^ 2)) = q11EdgeS004G018082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02AtanDown ^ 2) 3 q11EdgeS004G018082P02AtanP3 q11EdgeS004G018082P02AtanP4 q11EdgeS004G018082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e519dbe1d9ce921 : q11EdgeS004G018082P02AtanP5 = N3.frac (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanP5_exact : (q11EdgeS004G018082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P02AtanP5 = N3.frac (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e519dbe1d9ce921
  have hBridge2 : q11EdgeS004G018082P02AtanP4 = N3.frac (96779804337248743923607613017033633661047182665563900553738571344052308562234072481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83031e3d9c0941be
  have hBridge3 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge10 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96779804337248743923607613017033633661047182665563900553738571344052308562234072481 : Int) * (557758483906607806729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02AtanP4 * (q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P02AtanP4 * (q11EdgeS004G018082P02AtanDown ^ 2)) = q11EdgeS004G018082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02AtanDown ^ 2) 4 q11EdgeS004G018082P02AtanP4 q11EdgeS004G018082P02AtanP5 q11EdgeS004G018082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef9dafb21f255f8f : q11EdgeS004G018082P02AtanP6 = N3.frac (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanP6_exact : (q11EdgeS004G018082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P02AtanP6 = N3.frac (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef9dafb21f255f8f
  have hBridge2 : q11EdgeS004G018082P02AtanP5 = N3.frac (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e519dbe1d9ce921
  have hBridge3 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23616910973 : Int) * (-23616910973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (557758483906607806729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P02AtanDown ^ 2) = (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanDown) := pow_two q11EdgeS004G018082P02AtanDown
  have hBridge10 : (q11EdgeS004G018082P02AtanDown ^ 2) = N3.frac (557758483906607806729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53979756939922005950341695290323796633343265926036070390227601328469081463800740482570786175313025524649 : Int) * (557758483906607806729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P02AtanP5 * (q11EdgeS004G018082P02AtanDown ^ 2)) = N3.frac (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P02AtanP5 * (q11EdgeS004G018082P02AtanDown ^ 2)) = q11EdgeS004G018082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P02AtanDown ^ 2) 5 q11EdgeS004G018082P02AtanP5 q11EdgeS004G018082P02AtanP6 q11EdgeS004G018082P02AtanP5_exact hBridge19
def q11EdgeS004G018082P02AtanSeries : QI := ⟨((-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917 : Rat) / (45045 * 2 ^ 520)), ((-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G018082P02AtanShifted : QI := ⟨((6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G018082P02AtanPositive : QI := ⟨((3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G018082P02AtanValue : QI := ⟨((1240936168847 : Rat) / 1099511627776), ((1240936168849 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dbf19824bd178954 : q11EdgeS004G018082P02AtanSeries.lo = N3.frac (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f464dd0d045056a1 : q11EdgeS004G018082P02AtanSeries.hi = N3.frac (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanSeries_exact : atser q11EdgeS004G018082P02AtanRatio = q11EdgeS004G018082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P02AtanRatio q11EdgeS004G018082P02AtanDown q11EdgeS004G018082P02AtanUp q11EdgeS004G018082P02AtanH0 q11EdgeS004G018082P02AtanP6 q11EdgeS004G018082P02AtanSeries
    q11EdgeS004G018082P02AtanDown_exact q11EdgeS004G018082P02AtanUp_exact q11EdgeS004G018082P02AtanH0_exact q11EdgeS004G018082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P02AtanDown = N3.frac (-23616910973) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P02AtanUp = N3.frac (-5904227743) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G018082P02AtanH0 = N3.frac (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c658a4ca364ee327
  have hBridge7 : q11EdgeS004G018082P02AtanP6 = N3.frac (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef9dafb21f255f8f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23616910973 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23616910972 rfl
  have hBridge11 : q11EdgeS004G018082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-23616910973 : Int) * (8946120181908701651466770314115254835760777829102833470715790048707250408019784369243249097088669787520572610811642614275853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-211279723889896372116708789376299218717370026715153826539939416165678466625821172671074773307205747858868189755520740893245799164634969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanH0) = N3.frac (-211279723889896372116708789376299218717370026715153826539939416165678466625821172671074773307205747858868189755520740893245799164634969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G018082P02AtanDown) = N3.frac (23616910973) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23616910973) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23616910973 : Int) * (30107667392458089224246763731740617044294133383163041335919925855121804385174881079020987774449586672658281903394224417563121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (711050100412377744842726452035883407063180945736348844374339875977172550235796167479100846267697292524817936963598384591971006265026733 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G018082P02AtanDown) * q11EdgeS004G018082P02AtanP6) = N3.frac (711050100412377744842726452035883407063180945736348844374339875977172550235796167479100846267697292524817936963598384591971006265026733) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (711050100412377744842726452035883407063180945736348844374339875977172550235796167479100846267697292524817936963598384591971006265026733 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (711050100412377744842726452035883407063180945736348844374339875977172550235796167479100846267697292524817936963598384591971006265026733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G018082P02AtanDown) * q11EdgeS004G018082P02AtanP6) / (13 : Rat)) = N3.frac (711050100412377744842726452035883407063180945736348844374339875977172550235796167479100846267697292524817936963598384591971006265026733) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-211279723889896372116708789376299218717370026715153826539939416165678466625821172671074773307205747858868189755520740893245799164634969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (711050100412377744842726452035883407063180945736348844374339875977172550235796167479100846267697292524817936963598384591971006265026733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanH0) - (((-q11EdgeS004G018082P02AtanDown) * q11EdgeS004G018082P02AtanP6) / (13 : Rat))) = N3.frac (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-211279723889896372116708789376299218717370026715153826539939416165678466625821172671074773307205747858868189755520740893245799164634969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (711050100412377744842726452035883407063180945736348844374339875977172550235796167479100846267697292524817936963598384591971006265026733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3320479673830091757565453067243895128168745141096494945624924145475369620408027255822071926832291984141733521043797360983339116943245057871385707688612990661227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanH0) + (((-q11EdgeS004G018082P02AtanDown) * q11EdgeS004G018082P02AtanP6) / (13 : Rat))) = N3.frac (-3320479673830091757565453067243895128168745141096494945624924145475369620408027255822071926832291984141733521043797360983339116943245057871385707688612990661227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5904227743 : Int) * 1099511627776 - (-23616910973 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G018082P02AtanUp - q11EdgeS004G018082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3320479673830091757565453067243895128168745141096494945624924145475369620408027255822071926832291984141733521043797360983339116943245057871385707688612990661227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanH0) + (((-q11EdgeS004G018082P02AtanDown) * q11EdgeS004G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P02AtanUp - q11EdgeS004G018082P02AtanDown)) = N3.frac (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G018082P02AtanSeries.lo = N3.frac (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbf19824bd178954
  have hBridge53 : q11EdgeS004G018082P02AtanSeries.hi = N3.frac (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f464dd0d045056a1
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanH0) - (((-q11EdgeS004G018082P02AtanDown) * q11EdgeS004G018082P02AtanP6) / (13 : Rat))) = q11EdgeS004G018082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G018082P02AtanDown * q11EdgeS004G018082P02AtanH0) + (((-q11EdgeS004G018082P02AtanDown) * q11EdgeS004G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P02AtanUp - q11EdgeS004G018082P02AtanDown)) = q11EdgeS004G018082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d9d9fef45fae4c50 : q11EdgeS004G018082P02AtanShifted.lo = N3.frac (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08a7eaf79fbf5062 : q11EdgeS004G018082P02AtanShifted.hi = N3.frac (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanShifted_exact : atanS q11EdgeS004G018082P02AtanReduced = q11EdgeS004G018082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P02AtanReduced q11EdgeS004G018082P02AtanRatio q11EdgeS004G018082P02AtanIndex q11EdgeS004G018082P02AtanSeries q11EdgeS004G018082P02AtanShifted
    q11EdgeS004G018082P02AtanIndex_exact q11EdgeS004G018082P02AtanRatio_exact q11EdgeS004G018082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P02AtanSeries.lo = N3.frac (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbf19824bd178954
  have hBridge9 : q11EdgeS004G018082P02AtanSeries.hi = N3.frac (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f464dd0d045056a1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3320479673830091757570380644439752905940505235409103617635871989429322517899541431162593732605426051582363689908432503220536105246402794676608066762029625920917 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G018082P02AtanSeries.lo) = N3.frac (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3320479673689472594116469197181311080952711964854049342288580519984918895161702385846935584473972795729238525202902956870975355614919603806912166876991149683307 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G018082P02AtanSeries.hi) = N3.frac (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P02AtanShifted.lo = N3.frac (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d9fef45fae4c50
  have hBridge21 : q11EdgeS004G018082P02AtanShifted.hi = N3.frac (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08a7eaf79fbf5062
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G018082P02AtanSeries.lo) = q11EdgeS004G018082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G018082P02AtanSeries.hi) = q11EdgeS004G018082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_54a0cc8a02790d85 : q11EdgeS004G018082P02AtanPositive.lo = N3.frac (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98367f575f0b5857 : q11EdgeS004G018082P02AtanPositive.hi = N3.frac (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P02AtanPositive_exact : atanP q11EdgeS004G018082P02AtanMagnitude = q11EdgeS004G018082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P02AtanMagnitude q11EdgeS004G018082P02AtanReduced q11EdgeS004G018082P02AtanShifted q11EdgeS004G018082P02AtanPositive
    q11EdgeS004G018082P02AtanReduced_exact q11EdgeS004G018082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P02AtanMagnitude = N3.frac (2268581257333614053429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (2268581257333614053429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194553286558614053428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P02AtanShifted.lo = N3.frac (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d9fef45fae4c50
  have hBridge24 : q11EdgeS004G018082P02AtanShifted.hi = N3.frac (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08a7eaf79fbf5062
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1303962561905943238930932949198638344621379741109040045768898806730087758086948532949455345864693487893002610747950603551353758506179419232912154447331637234314118565531345281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P02AtanShifted.hi) = N3.frac (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6519812809516305706181866984785731941241447547851111774208564704160551436650093211720012654570704934478530861298544449511449721161268397959105280230378994739773689355501475963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P02AtanShifted.lo) = N3.frac (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P02AtanPositive.lo = N3.frac (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54a0cc8a02790d85
  have hBridge46 : q11EdgeS004G018082P02AtanPositive.hi = N3.frac (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98367f575f0b5857
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P02AtanShifted.hi) = q11EdgeS004G018082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P02AtanShifted.lo) = q11EdgeS004G018082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P02AtanValue_exact : atanI q11EdgeS004G018082P02AtanArgument = q11EdgeS004G018082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P02AtanArgument q11EdgeS004G018082P02AtanMagnitude q11EdgeS004G018082P02AtanPositive q11EdgeS004G018082P02AtanValue
    q11EdgeS004G018082P02AtanMagnitude_exact q11EdgeS004G018082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P02AtanArgument = N3.frac (2268581257333614053429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (2268581257333614053429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2268581257333614053429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P02AtanPositive.lo = N3.frac (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54a0cc8a02790d85
  have hBridge10 : q11EdgeS004G018082P02AtanPositive.hi = N3.frac (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98367f575f0b5857
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1240936168847 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2421890799033698257235494349785824438108809043354190474814055740471396248010262271278874641229783656361524393597300807791397922569587980450739532350679888314081172486331826176 rfl
  have hInt13 : (3328312033786156147063660776374441346764506821677345265808657658604435672749991797572265843675283982404332754451620015330692084585766999848508599948391351594382865380897857151 : Int) * 1099511627776 < ((1240936168847 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 527106799619935953459388248086159638123163775926006594031441453046410689170709035215463384946623398815709420133218060180805903852600170151004138154588950085918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P02AtanPositive.lo) = N3.frac (1240936168847) 1099511627776 := root129_rdn_cert (1240936168847 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1240936168849 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12109454092958899704845023177985572853721065662763160229333010720614474721021718091677998133101710375211874415590340921007917701671183786375865385315736097405000089241839992831 rfl
  have hInt17 : (16641560168944191223864826583046007370955357331027614385585016942994070644255745870726538466558706699670504415353718821278210339641726669147303587408790653168754822139276257157 : Int) * 1099511627776 ≤ (1240936168849 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2635533900309271348629389811374347527438798433637825114894475246974559964883138440793691997780324900674294653062253418853101430439756966632852967210608094594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G018082P02AtanPositive.hi) = N3.frac (1240936168849) 1099511627776 := root129_rup_cert (1240936168849 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P02AtanValue.lo = N3.frac (1240936168847) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082P02AtanValue.hi = N3.frac (1240936168849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1240936168847 : Int) * 1099511627776 = (1240936168847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P02AtanPositive.lo) = q11EdgeS004G018082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1240936168849 : Int) * 1099511627776 = (1240936168849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P02AtanPositive.hi) = q11EdgeS004G018082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P02 : EV := ⟨⟨((87242469727 : Rat) / 549755813888), ((174484939467 : Rat) / 1099511627776)⟩, ⟨((1243369545073 : Rat) / 2199023255552), ((621684772543 : Rat) / 1099511627776)⟩, ⟨((1240936168847 : Rat) / 1099511627776), ((1240936168849 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082P02AtU_exact : edge q11EdgeS004G018082P02U q11EdgeS004G018082Y = q11EdgeS004G018082P02 := by
  refine q11Edge082_exact q11EdgeS004G018082P02U q11EdgeS004G018082Y q11EdgeS004G018082P02LogArgument q11EdgeS004G018082P02AtanArgument q11EdgeS004G018082P02LogValue q11EdgeS004G018082P02AtanValue q11EdgeS004G018082P02
    q11EdgeS004G018082P02LogArgument_exact q11EdgeS004G018082P02AtanArgument_exact q11EdgeS004G018082P02LogValue_exact q11EdgeS004G018082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P02U = N3.frac (2268581257333614053429) (1425974688813266605000) := rfl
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
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (2268581257333614053429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2268581257333614053429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P02LogValue.lo = N3.frac (1243369545073) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082P02LogValue.hi = N3.frac (621684772543) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1243369545073 : Int) * (2199023255552 : Int) = (1243369545073 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.lo) = N3.frac (1243369545073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (621684772543 : Int) * (1099511627776 : Int) = (621684772543 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.hi) = N3.frac (621684772543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P02AtanValue.lo = N3.frac (1240936168847) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082P02AtanValue.hi = N3.frac (1240936168849) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1243369545073 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-955653710479 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.lo) - (1 : Rat)) = N3.frac (-955653710479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (241211654040684588087294033920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2268581257333614053429 : Int) * (-955653710479 : Int) * (241211654040684588087294033920000 : Int) = (-166767545853383338471566400244807 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.lo) - (1 : Rat))) = N3.frac (-166767545853383338471566400244807) (241211654040684588087294033920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (1240936168847 : Int) * (4899611722701405695523160064 : Int) = (4165000485275144317020078125 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.lo) = N3.frac (4165000485275144317020078125) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (241211654040684588087294033920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-166767545853383338471566400244807 : Int) * 4899611722701405695523160064 + (4165000485275144317020078125 : Int) * 241211654040684588087294033920000) * (3135751502528899645134822440960000 : Int) = (497622214482108962762486796817509 : Int) * 241211654040684588087294033920000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.lo)) = N3.frac (497622214482108962762486796817509) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((621684772543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-477826855233 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.hi) - (1 : Rat)) = N3.frac (-477826855233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (120605827020342294043647016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2268581257333614053429 : Int) * (-477826855233 : Int) * (120605827020342294043647016960000 : Int) = (-83383772925557378607116393095689 : Int) * 1425974688813266605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.hi) - (1 : Rat))) = N3.frac (-83383772925557378607116393095689) (120605827020342294043647016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (376893209438569668886396928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (1240936168849 : Int) * (376893209438569668886396928 : Int) = (320384652713988999372109375 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.hi) = N3.frac (320384652713988999372109375) (376893209438569668886396928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (120605827020342294043647016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (376893209438569668886396928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (120605827020342294043647016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-83383772925557378607116393095689 : Int) * 376893209438569668886396928 + (320384652713988999372109375 : Int) * 120605827020342294043647016960000) * (120605827020342294043647016960000 : Int) = (19139315942919101191958606904311 : Int) * 120605827020342294043647016960000 * 376893209438569668886396928 := rfl
  have hBridge77 : ((q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.hi)) = N3.frac (19139315942919101191958606904311) (120605827020342294043647016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (174484939454 : Int) * 3135751502528899645134822440960000 ≤ (497622214482108962762486796817509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176844009789248360581407371689984 rfl
  have hInt80 : (497622214482108962762486796817509 : Int) * 1099511627776 < ((174484939454 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1958907492739651284553415069270015 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.lo))) = N3.frac (174484939454) 1099511627776 := root129_rdn_cert (174484939454 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (120605827020342294043647016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((174484939467 : Int)-1) * 120605827020342294043647016960000 < (19139315942919101191958606904311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26836925847947602835224538382335 rfl
  have hInt84 : (19139315942919101191958606904311 : Int) * 1099511627776 ≤ (174484939467 : Int) * 120605827020342294043647016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93768901172394691208422478577664 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.hi))) = N3.frac (174484939467) 1099511627776 := root129_rup_cert (174484939467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P02.g.lo = N3.frac (87242469727) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (174484939454 : Int) * 549755813888 = (87242469727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.lo))) = q11EdgeS004G018082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P02.g.hi = N3.frac (174484939467) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (174484939467 : Int) * 1099511627776 = (174484939467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P02AtanValue.hi))) = q11EdgeS004G018082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P02.l.lo = N3.frac (1243369545073) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1243369545073 : Int) * 2199023255552 = (1243369545073 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.lo) = q11EdgeS004G018082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P02.l.hi = N3.frac (621684772543) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (621684772543 : Int) * 1099511627776 = (621684772543 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P02LogValue.hi) = q11EdgeS004G018082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P02.a.lo = N3.frac (1240936168847) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1240936168847 : Int) * 1099511627776 = (1240936168847 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082P02AtanValue.lo = q11EdgeS004G018082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P02.a.hi = N3.frac (1240936168849) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1240936168849 : Int) * 1099511627776 = (1240936168849 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082P02AtanValue.hi = q11EdgeS004G018082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P02_exact : edge (q11EdgeS004G018082X - pinnedEdge 2) q11EdgeS004G018082Y = q11EdgeS004G018082P02 := by
  rw [q11EdgeS004G018082P02U_exact]
  exact q11EdgeS004G018082P02AtU_exact

end Li2Lean.P0.Q11Data
end
