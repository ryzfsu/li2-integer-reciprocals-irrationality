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
def q11EdgeS004G018082E0U : Rat := ((2981568601740247355929 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082E0LogArgument : Rat := ((10043287408890358002470946318617875611453041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082E0AtanArgument : Rat := ((2981568601740247355929 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082E0U_exact : q11EdgeS004G018082X = q11EdgeS004G018082E0U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082E0U = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2981568601740247355929 : Int) * 1425974688813266605000 = (2981568601740247355929 : Int) * 1425974688813266605000 := rfl
  have hBridge6 : q11EdgeS004G018082X = q11EdgeS004G018082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G018082E0LogArgument_exact : q11EdgeS004G018082E0U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082E0LogArgument := by
  have hBridge1 : q11EdgeS004G018082E0U = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2981568601740247355929 : Int) * (2981568601740247355929 : Int) * (2033403813136092531312791050808226025000000 : Int) = (8889751326883293748370321318617875611453041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082E0U * q11EdgeS004G018082E0U) = N3.frac (8889751326883293748370321318617875611453041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0U ^ 2) = (q11EdgeS004G018082E0U * q11EdgeS004G018082E0U) := pow_two q11EdgeS004G018082E0U
  have hBridge8 : (q11EdgeS004G018082E0U ^ 2) = N3.frac (8889751326883293748370321318617875611453041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8889751326883293748370321318617875611453041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (10043287408890358002470946318617875611453041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082E0U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (10043287408890358002470946318617875611453041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082E0LogArgument = N3.frac (10043287408890358002470946318617875611453041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10043287408890358002470946318617875611453041 : Int) * 2033403813136092531312791050808226025000000 = (10043287408890358002470946318617875611453041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082E0U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082E0AtanArgument_exact : q11EdgeS004G018082E0U / q11EdgeS004G018082Y = q11EdgeS004G018082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G018082E0U = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2981568601740247355929 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (2981568601740247355929 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082E0U / q11EdgeS004G018082Y) = N3.frac (2981568601740247355929) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082E0AtanArgument = N3.frac (2981568601740247355929) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2981568601740247355929 : Int) * 1074027970775000000000 = (2981568601740247355929 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082E0U / q11EdgeS004G018082Y) = q11EdgeS004G018082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082E0LogK : Int := 2
def q11EdgeS004G018082E0LogDown : Rat := ((339415836141 : Rat) / 274877906944)
def q11EdgeS004G018082E0LogUp : Rat := ((1357663344565 : Rat) / 1099511627776)
def q11EdgeS004G018082E0LogY : Rat := ((64537929197 : Rat) / 614293743085)
theorem q11EdgeS004G018082E0LogK_exact : logRed q11EdgeS004G018082E0LogArgument = q11EdgeS004G018082E0LogK := by
  have hBridge1 : q11EdgeS004G018082E0LogArgument = N3.frac (10043287408890358002470946318617875611453041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-983211027910101618391673340186140091515439 : Int) * 10043287408890358002470946318617875611453041 + (4856227215223960875134378935667057821472179 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082E0LogArgument.num = (10043287408890358002470946318617875611453041 : Int) ∧ q11EdgeS004G018082E0LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (-983211027910101618391673340186140091515439) (4856227215223960875134378935667057821472179) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 10043287408890358002470946318617875611453041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10043287408890358002470946318617875611453041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10043287408890358002470946318617875611453041 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (10043287408890358002470946318617875611453041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (10043287408890358002470946318617875611453041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082E0LogArgument / pow2z (2 : Int)) = N3.frac (10043287408890358002470946318617875611453041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (10043287408890358002470946318617875611453041 : Int) * 3 ≤ (4 : Int) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2404598783506406493591817857077989565640877 rfl
  have hBridge42 : (q11EdgeS004G018082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8133615252544370125251164203232904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8133615252544370125251164203232904099999999 rfl
  have hInt45 : (2 : Int) * 8133615252544370125251164203232904100000000 ≤ (10043287408890358002470946318617875611453041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13862631721582333756910510549387818634359123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G018082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10043287408890358002470946318617875611453041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G018082E0LogDown_exact : rdn (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK) = q11EdgeS004G018082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G018082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogArgument = N3.frac (10043287408890358002470946318617875611453041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10043287408890358002470946318617875611453041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (10043287408890358002470946318617875611453041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK) = N3.frac (10043287408890358002470946318617875611453041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8133615252544370125251164203232904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1357663344564 : Int) * 8133615252544370125251164203232904100000000 ≤ (10043287408890358002470946318617875611453041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5089766150998834234718346219156106095266816 rfl
  have hInt18 : (10043287408890358002470946318617875611453041 : Int) * 1099511627776 < ((1357663344564 : Int)+1) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3043849101545535890532817984076798004733183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK)) = N3.frac (1357663344564) 1099511627776 := root129_rdn_cert (1357663344564 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082E0LogDown = N3.frac (339415836141) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1357663344564 : Int) * 274877906944 = (339415836141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK)) = q11EdgeS004G018082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082E0LogUp_exact : rup (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK) = q11EdgeS004G018082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G018082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogArgument = N3.frac (10043287408890358002470946318617875611453041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8133615252544370125251164203232904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10043287408890358002470946318617875611453041 : Int) * 1 * (8133615252544370125251164203232904100000000 : Int) = (10043287408890358002470946318617875611453041 : Int) * 2033403813136092531312791050808226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK) = N3.frac (10043287408890358002470946318617875611453041) (8133615252544370125251164203232904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8133615252544370125251164203232904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1357663344565 : Int)-1) * 8133615252544370125251164203232904100000000 < (10043287408890358002470946318617875611453041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089766150998834234718346219156106095266815 rfl
  have hInt18 : (10043287408890358002470946318617875611453041 : Int) * 1099511627776 ≤ (1357663344565 : Int) * 8133615252544370125251164203232904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3043849101545535890532817984076798004733184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK)) = N3.frac (1357663344565) 1099511627776 := root129_rup_cert (1357663344565 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082E0LogUp = N3.frac (1357663344565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1357663344565 : Int) * 1099511627776 = (1357663344565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082E0LogArgument / pow2z q11EdgeS004G018082E0LogK)) = q11EdgeS004G018082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082E0LogY_exact : logCoordinate q11EdgeS004G018082E0LogDown = q11EdgeS004G018082E0LogY := by
  have hBridge1 : q11EdgeS004G018082E0LogDown = N3.frac (339415836141) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((339415836141 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (64537929197 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082E0LogDown - (1 : Rat)) = N3.frac (64537929197) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((339415836141 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (614293743085 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082E0LogDown + (1 : Rat)) = N3.frac (614293743085) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64537929197 : Int) * 274877906944 * (614293743085 : Int) = (64537929197 : Int) * 274877906944 * (614293743085 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082E0LogDown - (1 : Rat)) / (q11EdgeS004G018082E0LogDown + (1 : Rat))) = N3.frac (64537929197) (614293743085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082E0LogDown = ((q11EdgeS004G018082E0LogDown - (1 : Rat)) / (q11EdgeS004G018082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082E0LogDown = N3.frac (64537929197) (614293743085) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt23 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64537929197 : Int) * 614293743085 = (64537929197 : Int) * 614293743085 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082E0LogDown = q11EdgeS004G018082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082E0LogH0 : Rat := ((760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916 : Rat) / 757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875)
def q11EdgeS004G018082E0LogH1 : Rat := ((673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649 : Rat) / 2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875)
def q11EdgeS004G018082E0LogH2 : Rat := ((1072412195831974457656968626368621972718513247828271651418783683837999136 : Rat) / 5319756397265981170206489540126697245318638488831921701289927447470796875)
def q11EdgeS004G018082E0LogH3 : Rat := ((14219534862171277134481848123074947008836667067103 : Rat) / 98681922533808217773949462542686088512630018533125)
def q11EdgeS004G018082E0LogH4 : Rat := ((4188411129472512704072756 : Rat) / 37358323476544618546405275)
def q11EdgeS004G018082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082E0LogP1 : Rat := ((4165144305036985064809 : Rat) / 377356802793379985317225)
def q11EdgeS004G018082E0LogP2 : Rat := ((17348427081782029289119892420508925930206481 : Rat) / 142398156614441872689681764130860156583881700625)
def q11EdgeS004G018082E0LogP3 : Rat := ((72258702261033821244874837473965053459609982317532372310536827129 : Rat) / 53734913103696779497035247880067648942612509988201229305958863105765625)
def q11EdgeS004G018082E0LogP4 : Rat := ((300967922211908136756617010456568745109383004723425487042249435815984571969947294403361 : Rat) / 20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625)
def q11EdgeS004G018082E0LogP5 : Rat := ((1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049 : Rat) / 7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625)
def q11EdgeS004G018082E0LogP6 : Rat := ((5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641 : Rat) / 2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625)
theorem q11EdgeS004G018082E0LogH6_exact : hsum (q11EdgeS004G018082E0LogY ^ 2) 6 0 = q11EdgeS004G018082E0LogH6 := by
  have hBridge1 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt2 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge6 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge8 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082E0LogH5_exact : hsum (q11EdgeS004G018082E0LogY ^ 2) 5 1 = q11EdgeS004G018082E0LogH5 := by
  have hBridge1 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt2 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge6 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge8 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4165144305036985064809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 377356802793379985317225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH6)) = q11EdgeS004G018082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 5 0 q11EdgeS004G018082E0LogH6 q11EdgeS004G018082E0LogH5 q11EdgeS004G018082E0LogH6_exact hBridge32
theorem q11EdgeS004G018082E0LogH4_exact : hsum (q11EdgeS004G018082E0LogY ^ 2) 4 2 = q11EdgeS004G018082E0LogH4 := by
  have hBridge1 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt2 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge6 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge8 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogH4 = N3.frac (4188411129472512704072756) (37358323476544618546405275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4150924830727179838489475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4165144305036985064809 : Int) * (1 : Int) * (4150924830727179838489475 : Int) = (4165144305036985064809 : Int) * 377356802793379985317225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH5) = N3.frac (4165144305036985064809) (4150924830727179838489475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4150924830727179838489475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37358323476544618546405275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4150924830727179838489475 + (4165144305036985064809 : Int) * 9) * (37358323476544618546405275 : Int) = (4188411129472512704072756 : Int) * 9 * 4150924830727179838489475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH5)) = N3.frac (4188411129472512704072756) (37358323476544618546405275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37358323476544618546405275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37358323476544618546405275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4188411129472512704072756 : Int) * 37358323476544618546405275 = (4188411129472512704072756 : Int) * 37358323476544618546405275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH5)) = q11EdgeS004G018082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 4 1 q11EdgeS004G018082E0LogH5 q11EdgeS004G018082E0LogH4 q11EdgeS004G018082E0LogH5_exact hBridge32
theorem q11EdgeS004G018082E0LogH3_exact : hsum (q11EdgeS004G018082E0LogY ^ 2) 3 3 = q11EdgeS004G018082E0LogH3 := by
  have hBridge1 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt2 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge6 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge8 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogH3 = N3.frac (14219534862171277134481848123074947008836667067103) (98681922533808217773949462542686088512630018533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E0LogH4 = N3.frac (4188411129472512704072756) (37358323476544618546405275) := rfl
  have hInt19 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37358323476544618546405275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14097417504829745396278494648955155501804288361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4165144305036985064809 : Int) * (4188411129472512704072756 : Int) * (14097417504829745396278494648955155501804288361875 : Int) = (17445336763075962600479067731398786718911243604 : Int) * 377356802793379985317225 * 37358323476544618546405275 := rfl
  have hBridge23 : ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH4) = N3.frac (17445336763075962600479067731398786718911243604) (14097417504829745396278494648955155501804288361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14097417504829745396278494648955155501804288361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98681922533808217773949462542686088512630018533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14097417504829745396278494648955155501804288361875 + (17445336763075962600479067731398786718911243604 : Int) * 7) * (98681922533808217773949462542686088512630018533125 : Int) = (14219534862171277134481848123074947008836667067103 : Int) * 7 * 14097417504829745396278494648955155501804288361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH4)) = N3.frac (14219534862171277134481848123074947008836667067103) (98681922533808217773949462542686088512630018533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98681922533808217773949462542686088512630018533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98681922533808217773949462542686088512630018533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14219534862171277134481848123074947008836667067103 : Int) * 98681922533808217773949462542686088512630018533125 = (14219534862171277134481848123074947008836667067103 : Int) * 98681922533808217773949462542686088512630018533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH4)) = q11EdgeS004G018082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 3 2 q11EdgeS004G018082E0LogH4 q11EdgeS004G018082E0LogH3 q11EdgeS004G018082E0LogH4_exact hBridge32
theorem q11EdgeS004G018082E0LogH2_exact : hsum (q11EdgeS004G018082E0LogY ^ 2) 2 4 = q11EdgeS004G018082E0LogH2 := by
  have hBridge1 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt2 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge6 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge8 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogH2 = N3.frac (1072412195831974457656968626368621972718513247828271651418783683837999136) (5319756397265981170206489540126697245318638488831921701289927447470796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E0LogH3 = N3.frac (14219534862171277134481848123074947008836667067103) (98681922533808217773949462542686088512630018533125) := rfl
  have hInt19 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98681922533808217773949462542686088512630018533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4165144305036985064809 : Int) * (14219534862171277134481848123074947008836667067103 : Int) * (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) = (8460916378778223615670718343282523654785550061887311160798194343839761 : Int) * 377356802793379985317225 * 98681922533808217773949462542686088512630018533125 := rfl
  have hBridge23 : ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH3) = N3.frac (8460916378778223615670718343282523654785550061887311160798194343839761) (5319756397265981170206489540126697245318638488831921701289927447470796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5319756397265981170206489540126697245318638488831921701289927447470796875 + (8460916378778223615670718343282523654785550061887311160798194343839761 : Int) * 5) * (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) = (1072412195831974457656968626368621972718513247828271651418783683837999136 : Int) * 5 * 5319756397265981170206489540126697245318638488831921701289927447470796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH3)) = N3.frac (1072412195831974457656968626368621972718513247828271651418783683837999136) (5319756397265981170206489540126697245318638488831921701289927447470796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1072412195831974457656968626368621972718513247828271651418783683837999136 : Int) * 5319756397265981170206489540126697245318638488831921701289927447470796875 = (1072412195831974457656968626368621972718513247828271651418783683837999136 : Int) * 5319756397265981170206489540126697245318638488831921701289927447470796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH3)) = q11EdgeS004G018082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 2 3 q11EdgeS004G018082E0LogH3 q11EdgeS004G018082E0LogH2 q11EdgeS004G018082E0LogH3_exact hBridge32
theorem q11EdgeS004G018082E0LogH1_exact : hsum (q11EdgeS004G018082E0LogY ^ 2) 1 5 = q11EdgeS004G018082E0LogH1 := by
  have hBridge1 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt2 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge6 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge8 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogH1 = N3.frac (673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649) (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E0LogH2 = N3.frac (1072412195831974457656968626368621972718513247828271651418783683837999136) (5319756397265981170206489540126697245318638488831921701289927447470796875) := rfl
  have hInt19 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5319756397265981170206489540126697245318638488831921701289927447470796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4165144305036985064809 : Int) * (1072412195831974457656968626368621972718513247828271651418783683837999136 : Int) * (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) = (4466751550121756383780194092673814251303104012243994929284945736294943815252020643901846005024 : Int) * 377356802793379985317225 * 5319756397265981170206489540126697245318638488831921701289927447470796875 := rfl
  have hBridge23 : ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH2) = N3.frac (4466751550121756383780194092673814251303104012243994929284945736294943815252020643901846005024) (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 + (4466751550121756383780194092673814251303104012243994929284945736294943815252020643901846005024 : Int) * 3) * (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) = (673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649 : Int) * 3 * 2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH2)) = N3.frac (673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649) (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649 : Int) * 2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 = (673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649 : Int) * 2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH2)) = q11EdgeS004G018082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 1 4 q11EdgeS004G018082E0LogH2 q11EdgeS004G018082E0LogH1 q11EdgeS004G018082E0LogH2_exact hBridge32
theorem q11EdgeS004G018082E0LogH0_exact : hsum (q11EdgeS004G018082E0LogY ^ 2) 0 6 = q11EdgeS004G018082E0LogH0 := by
  have hBridge1 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt2 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge6 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge8 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E0LogH0 = N3.frac (760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916) (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E0LogH1 = N3.frac (673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649) (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875) := rfl
  have hInt19 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4165144305036985064809 : Int) * (673615506787428573095592353246030195012229935377864310545706311702923736401505386360391983895649 : Int) * (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) = (2805705791880260679998263135886649807550278168974127788839760279821528702617064342971405458450315828783969662558116041 : Int) * 377356802793379985317225 * 2007446265711920450135436477460069142282780494096860946849264097899886377758760097149470413671875 := rfl
  have hBridge23 : ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH1) = N3.frac (2805705791880260679998263135886649807550278168974127788839760279821528702617064342971405458450315828783969662558116041) (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 + (2805705791880260679998263135886649807550278168974127788839760279821528702617064342971405458450315828783969662558116041 : Int) * 1) * (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) = (760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916 : Int) * 1 * 757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH1)) = N3.frac (760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916) (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916 : Int) * 757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 = (760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916 : Int) * 757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082E0LogY ^ 2) * q11EdgeS004G018082E0LogH1)) = q11EdgeS004G018082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 0 5 q11EdgeS004G018082E0LogH1 q11EdgeS004G018082E0LogH0 q11EdgeS004G018082E0LogH1_exact hBridge32
theorem q11EdgeS004G018082E0LogP0_exact : (q11EdgeS004G018082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082E0LogP0 := by
  have hBridge1 : q11EdgeS004G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082E0LogP1_exact : (q11EdgeS004G018082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082E0LogP1 := by
  have hBridge1 : q11EdgeS004G018082E0LogP1 = N3.frac (4165144305036985064809) (377356802793379985317225) := rfl
  have hBridge2 : q11EdgeS004G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt4 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge8 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge10 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4165144305036985064809 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 1 * 377356802793379985317225 := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogP0 * (q11EdgeS004G018082E0LogY ^ 2)) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4165144305036985064809 : Int) * 377356802793379985317225 = (4165144305036985064809 : Int) * 377356802793379985317225 := rfl
  have hBridge19 : (q11EdgeS004G018082E0LogP0 * (q11EdgeS004G018082E0LogY ^ 2)) = q11EdgeS004G018082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 0 q11EdgeS004G018082E0LogP0 q11EdgeS004G018082E0LogP1 q11EdgeS004G018082E0LogP0_exact hBridge19
theorem q11EdgeS004G018082E0LogP2_exact : (q11EdgeS004G018082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082E0LogP2 := by
  have hBridge1 : q11EdgeS004G018082E0LogP2 = N3.frac (17348427081782029289119892420508925930206481) (142398156614441872689681764130860156583881700625) := rfl
  have hBridge2 : q11EdgeS004G018082E0LogP1 = N3.frac (4165144305036985064809) (377356802793379985317225) := rfl
  have hBridge3 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt4 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge8 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge10 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge9.trans hBridge8
  have hInt11 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142398156614441872689681764130860156583881700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4165144305036985064809 : Int) * (4165144305036985064809 : Int) * (142398156614441872689681764130860156583881700625 : Int) = (17348427081782029289119892420508925930206481 : Int) * 377356802793379985317225 * 377356802793379985317225 := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogP1 * (q11EdgeS004G018082E0LogY ^ 2)) = N3.frac (17348427081782029289119892420508925930206481) (142398156614441872689681764130860156583881700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142398156614441872689681764130860156583881700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142398156614441872689681764130860156583881700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17348427081782029289119892420508925930206481 : Int) * 142398156614441872689681764130860156583881700625 = (17348427081782029289119892420508925930206481 : Int) * 142398156614441872689681764130860156583881700625 := rfl
  have hBridge19 : (q11EdgeS004G018082E0LogP1 * (q11EdgeS004G018082E0LogY ^ 2)) = q11EdgeS004G018082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 1 q11EdgeS004G018082E0LogP1 q11EdgeS004G018082E0LogP2 q11EdgeS004G018082E0LogP1_exact hBridge19
theorem q11EdgeS004G018082E0LogP3_exact : (q11EdgeS004G018082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082E0LogP3 := by
  have hBridge1 : q11EdgeS004G018082E0LogP3 = N3.frac (72258702261033821244874837473965053459609982317532372310536827129) (53734913103696779497035247880067648942612509988201229305958863105765625) := rfl
  have hBridge2 : q11EdgeS004G018082E0LogP2 = N3.frac (17348427081782029289119892420508925930206481) (142398156614441872689681764130860156583881700625) := rfl
  have hBridge3 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt4 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge8 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge10 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge9.trans hBridge8
  have hInt11 : (142398156614441872689681764130860156583881700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53734913103696779497035247880067648942612509988201229305958863105765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17348427081782029289119892420508925930206481 : Int) * (4165144305036985064809 : Int) * (53734913103696779497035247880067648942612509988201229305958863105765625 : Int) = (72258702261033821244874837473965053459609982317532372310536827129 : Int) * 142398156614441872689681764130860156583881700625 * 377356802793379985317225 := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogP2 * (q11EdgeS004G018082E0LogY ^ 2)) = N3.frac (72258702261033821244874837473965053459609982317532372310536827129) (53734913103696779497035247880067648942612509988201229305958863105765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53734913103696779497035247880067648942612509988201229305958863105765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53734913103696779497035247880067648942612509988201229305958863105765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72258702261033821244874837473965053459609982317532372310536827129 : Int) * 53734913103696779497035247880067648942612509988201229305958863105765625 = (72258702261033821244874837473965053459609982317532372310536827129 : Int) * 53734913103696779497035247880067648942612509988201229305958863105765625 := rfl
  have hBridge19 : (q11EdgeS004G018082E0LogP2 * (q11EdgeS004G018082E0LogY ^ 2)) = q11EdgeS004G018082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 2 q11EdgeS004G018082E0LogP2 q11EdgeS004G018082E0LogP3 q11EdgeS004G018082E0LogP2_exact hBridge19
theorem q11EdgeS004G018082E0LogP4_exact : (q11EdgeS004G018082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082E0LogP4 := by
  have hBridge1 : q11EdgeS004G018082E0LogP4 = N3.frac (300967922211908136756617010456568745109383004723425487042249435815984571969947294403361) (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625) := rfl
  have hBridge2 : q11EdgeS004G018082E0LogP3 = N3.frac (72258702261033821244874837473965053459609982317532372310536827129) (53734913103696779497035247880067648942612509988201229305958863105765625) := rfl
  have hBridge3 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt4 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge8 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge10 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge9.trans hBridge8
  have hInt11 : (53734913103696779497035247880067648942612509988201229305958863105765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72258702261033821244874837473965053459609982317532372310536827129 : Int) * (4165144305036985064809 : Int) * (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 : Int) = (300967922211908136756617010456568745109383004723425487042249435815984571969947294403361 : Int) * 53734913103696779497035247880067648942612509988201229305958863105765625 * 377356802793379985317225 := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogP3 * (q11EdgeS004G018082E0LogY ^ 2)) = N3.frac (300967922211908136756617010456568745109383004723425487042249435815984571969947294403361) (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300967922211908136756617010456568745109383004723425487042249435815984571969947294403361 : Int) * 20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 = (300967922211908136756617010456568745109383004723425487042249435815984571969947294403361 : Int) * 20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 := rfl
  have hBridge19 : (q11EdgeS004G018082E0LogP3 * (q11EdgeS004G018082E0LogY ^ 2)) = q11EdgeS004G018082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 3 q11EdgeS004G018082E0LogP3 q11EdgeS004G018082E0LogP4 q11EdgeS004G018082E0LogP3_exact hBridge19
theorem q11EdgeS004G018082E0LogP5_exact : (q11EdgeS004G018082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082E0LogP5 := by
  have hBridge1 : q11EdgeS004G018082E0LogP5 = N3.frac (1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049) (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625) := rfl
  have hBridge2 : q11EdgeS004G018082E0LogP4 = N3.frac (300967922211908136756617010456568745109383004723425487042249435815984571969947294403361) (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625) := rfl
  have hBridge3 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt4 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge8 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge10 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge9.trans hBridge8
  have hInt11 : (20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300967922211908136756617010456568745109383004723425487042249435815984571969947294403361 : Int) * (4165144305036985064809 : Int) * (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 : Int) = (1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049 : Int) * 20277235007191115657933701792525950932149297920170312594437011089897842199583435324742125390625 * 377356802793379985317225 := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogP4 * (q11EdgeS004G018082E0LogY ^ 2)) = N3.frac (1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049) (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049 : Int) * 7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 = (1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049 : Int) * 7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 := rfl
  have hBridge19 : (q11EdgeS004G018082E0LogP4 * (q11EdgeS004G018082E0LogY ^ 2)) = q11EdgeS004G018082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 4 q11EdgeS004G018082E0LogP4 q11EdgeS004G018082E0LogP5 q11EdgeS004G018082E0LogP4_exact hBridge19
theorem q11EdgeS004G018082E0LogP6_exact : (q11EdgeS004G018082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082E0LogP6 := by
  have hBridge1 : q11EdgeS004G018082E0LogP6 = N3.frac (5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641) (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625) := rfl
  have hBridge2 : q11EdgeS004G018082E0LogP5 = N3.frac (1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049) (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625) := rfl
  have hBridge3 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hInt4 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge8 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge10 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge9.trans hBridge8
  have hInt11 : (7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1253574827199743497103422005238800673724671249905198099669575576737151153013286479626770067492927509572423049 : Int) * (4165144305036985064809 : Int) * (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 : Int) = (5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641 : Int) * 7651752571803638819769195744430167469501508663494111242093388331668158593853715425149235828044483623423502367666015625 * 377356802793379985317225 := rfl
  have hBridge15 : (q11EdgeS004G018082E0LogP5 * (q11EdgeS004G018082E0LogY ^ 2)) = N3.frac (5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641) (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641 : Int) * 2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 = (5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641 : Int) * 2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 := rfl
  have hBridge19 : (q11EdgeS004G018082E0LogP5 * (q11EdgeS004G018082E0LogY ^ 2)) = q11EdgeS004G018082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0LogY ^ 2) 5 q11EdgeS004G018082E0LogP5 q11EdgeS004G018082E0LogP6 q11EdgeS004G018082E0LogP5_exact hBridge19
def q11EdgeS004G018082E0LogPositive : QI := ⟨((1756132657629 : Rat) / 1099511627776), ((54879145551 : Rat) / 34359738368)⟩
theorem q11EdgeS004G018082E0LogPositive_exact : logPos q11EdgeS004G018082E0LogArgument q11EdgeS004G018082E0LogK = q11EdgeS004G018082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082E0LogArgument q11EdgeS004G018082E0LogK q11EdgeS004G018082E0LogDown q11EdgeS004G018082E0LogUp q11EdgeS004G018082E0LogY q11EdgeS004G018082E0LogH0 q11EdgeS004G018082E0LogP6 q11EdgeS004G018082E0LogPositive
    q11EdgeS004G018082E0LogDown_exact q11EdgeS004G018082E0LogUp_exact q11EdgeS004G018082E0LogY_exact q11EdgeS004G018082E0LogH0_exact q11EdgeS004G018082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E0LogDown = N3.frac (339415836141) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082E0LogUp = N3.frac (1357663344565) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082E0LogY = N3.frac (64537929197) (614293743085) := rfl
  have hBridge7 : q11EdgeS004G018082E0LogH0 = N3.frac (760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916) (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875) := rfl
  have hBridge8 : q11EdgeS004G018082E0LogP6 = N3.frac (5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641) (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (339415836141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339415836140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (614293743085 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614293743084 rfl
  have hInt15 : (0 : Int) * 614293743085 ≤ (64537929197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64537929197 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G018082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64537929197 : Int) * (760329210400440503837148641834473229288199635854891140756085205114969229494134891432745752434854194547710704061493662916 : Int) * (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 : Int) = (49070072747234545254252905865077945465593774806404147008258788014609106377926121750053827257943110362738616857159698351336992558452 : Int) * 614293743085 * 757523504608560243157150378698586579480649357685917012967245444835147700791517827089774346976403878718926734398935546875 := rfl
  have hBridge21 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0) = N3.frac (49070072747234545254252905865077945465593774806404147008258788014609106377926121750053827257943110362738616857159698351336992558452) (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49070072747234545254252905865077945465593774806404147008258788014609106377926121750053827257943110362738616857159698351336992558452 : Int) * (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 : Int) = (98140145494469090508505811730155890931187549612808294016517576029218212755852243500107654515886220725477233714319396702673985116904 : Int) * 1 * 465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) = N3.frac (98140145494469090508505811730155890931187549612808294016517576029218212755852243500107654515886220725477233714319396702673985116904) (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1773736869958457818209939622170778506872128841850233314421417510962896441592275474215188552549252514350370082055425607678815439834396696450251143798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64537929197 : Int) * (5221320052448734270648015650360617157833911374979007484335517882036098501088620858103165348249712193350978075683760979346430382641 : Int) * (1773736869958457818209939622170778506872128841850233314421417510962896441592275474215188552549252514350370082055425607678815439834396696450251143798828125 : Int) = (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277 : Int) * 614293743085 * 2887440886261843860059767683594488856394875063958886740581552916799714894156588712335099450949102473634826477137771134878879750155117431640625 := rfl
  have hBridge31 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) = N3.frac (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277) (1773736869958457818209939622170778506872128841850233314421417510962896441592275474215188552549252514350370082055425607678815439834396696450251143798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (614293743085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (64537929197 : Int) * (64537929197 : Int) * (377356802793379985317225 : Int) = (4165144305036985064809 : Int) * 614293743085 * 614293743085 := rfl
  have hBridge36 : (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) = N3.frac (4165144305036985064809) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G018082E0LogY ^ 2) = (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogY) := pow_two q11EdgeS004G018082E0LogY
  have hBridge38 : (q11EdgeS004G018082E0LogY ^ 2) = N3.frac (4165144305036985064809) (377356802793379985317225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 377356802793379985317225 - (4165144305036985064809 : Int) * 1) * (377356802793379985317225 : Int) = (373191658488343000252416 : Int) * 1 * 377356802793379985317225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2)) = N3.frac (373191658488343000252416) (377356802793379985317225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1773736869958457818209939622170778506872128841850233314421417510962896441592275474215188552549252514350370082055425607678815439834396696450251143798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (377356802793379985317225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1754158926834462269527787267280405113864431278056864890534389690568380383354541106239645774701475841803700001686408387227452159808251555846553600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (373191658488343000252416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277 : Int) * 377356802793379985317225 * (1754158926834462269527787267280405113864431278056864890534389690568380383354541106239645774701475841803700001686408387227452159808251555846553600000000000 : Int) = (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277 : Int) * 1773736869958457818209939622170778506872128841850233314421417510962896441592275474215188552549252514350370082055425607678815439834396696450251143798828125 * (373191658488343000252416 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))) = N3.frac (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277) (1754158926834462269527787267280405113864431278056864890534389690568380383354541106239645774701475841803700001686408387227452159808251555846553600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1754158926834462269527787267280405113864431278056864890534389690568380383354541106239645774701475841803700001686408387227452159808251555846553600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277 : Int) * (877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 : Int) = (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277 : Int) * 1 * 1754158926834462269527787267280405113864431278056864890534389690568380383354541106239645774701475841803700001686408387227452159808251555846553600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2)))) = N3.frac (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277) (877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G018082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G018082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G018082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1357663344565 : Int) * 274877906944 - (339415836141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G018082E0LogUp - q11EdgeS004G018082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1357663344564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (339415836141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1357663344564 : Int) = (1 : Int) * 1099511627776 * (339415836141 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G018082E0LogUp - q11EdgeS004G018082E0LogDown) / q11EdgeS004G018082E0LogDown) = N3.frac (1) (1357663344564) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28943622292768627447208489910126684378763116087938270693817429894378276325349928252954155282574351389761050027825738389252960636836150671468134400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((98140145494469090508505811730155890931187549612808294016517576029218212755852243500107654515886220725477233714319396702673985116904 : Int) * 877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 - (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277 : Int) * 465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375) * (28943622292768627447208489910126684378763116087938270693817429894378276325349928252954155282574351389761050027825738389252960636836150671468134400000000000 : Int) = (6104180610216913687032461015208546997813327587825755588913594191364592874168291636540240501372872610268993198998136109662529814918273923468538492174387203 : Int) * 465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 * 877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) = N3.frac (6104180610216913687032461015208546997813327587825755588913594191364592874168291636540240501372872610268993198998136109662529814918273923468538492174387203) (28943622292768627447208489910126684378763116087938270693817429894378276325349928252954155282574351389761050027825738389252960636836150671468134400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G018082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28943622292768627447208489910126684378763116087938270693817429894378276325349928252954155282574351389761050027825738389252960636836150671468134400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6104180610216913687032461015208546997813327587825755588913594191364592874168291636540240501372872610268993198998136109662529814918273923468538492174387203 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 28943622292768627447208489910126684378763116087938270693817429894378276325349928252954155282574351389761050027825738389252960636836150671468134400000000000) * (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 : Int) = (451450790869785368972509808952824119813116765711225304717981984903589855007354700504859589657892887408074405417446001450886648860544202206915094159660984995385579 : Int) * 28943622292768627447208489910126684378763116087938270693817429894378276325349928252954155282574351389761050027825738389252960636836150671468134400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) + ((q11EdgeS004G018082E0LogK : Rat) * L2.lo)) = N3.frac (451450790869785368972509808952824119813116765711225304717981984903589855007354700504859589657892887408074405417446001450886648860544202206915094159660984995385579) (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((98140145494469090508505811730155890931187549612808294016517576029218212755852243500107654515886220725477233714319396702673985116904 : Int) * 877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 + (336973183859812738831349069351521417649508346203968102385378739663173123261375240362639468966923773410112997219177873447731303369574475869277 : Int) * 465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375) * (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 : Int) = (1220836122047830783433441731194283207278105600278124627952611217224405574197212212535098253447361363044162033608640713495799110913164837898186081516351897 : Int) * 465341949120859719501723664012980000908114949259282975686331686809698761888053103221483295932146690830961878307797744729505224609375 * 877079463417231134763893633640202556932215639028432445267194845284190191677270553119822887350737920901850000843204193613726079904125777923276800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) = N3.frac (1220836122047830783433441731194283207278105600278124627952611217224405574197212212535098253447361363044162033608640713495799110913164837898186081516351897) (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1357663344564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1220836122047830783433441731194283207278105600278124627952611217224405574197212212535098253447361363044162033608640713495799110913164837898186081516351897 : Int) * 1357663344564 + (1 : Int) * 5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000) * (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 : Int) = (1220836122052094524133027839880498965256911021554716423169842832808367937395198710151996129269116206778858268002653736069782520268675838017564001516351897 : Int) * 5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 * 1357663344564 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) + ((q11EdgeS004G018082E0LogUp - q11EdgeS004G018082E0LogDown) / q11EdgeS004G018082E0LogDown)) = N3.frac (1220836122052094524133027839880498965256911021554716423169842832808367937395198710151996129269116206778858268002653736069782520268675838017564001516351897) (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G018082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1220836122052094524133027839880498965256911021554716423169842832808367937395198710151996129269116206778858268002653736069782520268675838017564001516351897 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000) * (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 : Int) = (451450790870210749184331736968248778830359387779272959949360365810358637763168536188536315220621483893730718421159685762077126267582842279159112095999311004593941 : Int) * 5788724458553725489441697982025336875752623217587654138763485978875655265069985650590831056514870277952210005565147677850592127367230134293626880000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) + ((q11EdgeS004G018082E0LogUp - q11EdgeS004G018082E0LogDown) / q11EdgeS004G018082E0LogDown)) + ((q11EdgeS004G018082E0LogK : Rat) * L2.hi)) = N3.frac (451450790870210749184331736968248778830359387779272959949360365810358637763168536188536315220621483893730718421159685762077126267582842279159112095999311004593941) (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1756132657629 : Int) * 282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 ≤ (451450790869785368972509808952824119813116765711225304717981984903589855007354700504859589657892887408074405417446001450886648860544202206915094159660984995385579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217652440993891013602230673546754083179185028449897927696227699148209892722924639029813650187567395993406253924068890681347708986150033356936448595909815046242304 rfl
  have hInt114 : (451450790869785368972509808952824119813116765711225304717981984903589855007354700504859589657892887408074405417446001450886648860544202206915094159660984995385579 : Int) * 1099511627776 < ((1756132657629 : Int)+1) * 282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65000120458927613811914735731826818957173527096374247048083139664077962016820754065441772493822754297229000253916835776200734732953000544119551404090184953757695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) + ((q11EdgeS004G018082E0LogK : Rat) * L2.lo))) = N3.frac (1756132657629) 1099511627776 := root129_rdn_cert (1756132657629 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1756132657632 : Int)-1) * 282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 < (451450790870210749184331736968248778830359387779272959949360365810358637763168536188536315220621483893730718421159685762077126267582842279159112095999311004593941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120057807212281509664203926927784120071924759150239081184309245830623783425024208880651522872632841815924715611332583969857687110346363816717620035553882816905215 rfl
  have hInt118 : (451450790870210749184331736968248778830359387779272959949360365810358637763168536188536315220621483893730718421159685762077126267582842279159112095999311004593941 : Int) * 1099511627776 ≤ (1756132657632 : Int) * 282652561452818627414145409278580902136358555546272174744310838812287854739745393095255422681390150290635254177985726457548443719103033901056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162594754240537117749941482350796782064433796396033093560001592981664071314721184214603899808757308474710538566653142487690756608756670084338379964446117183094784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) + ((q11EdgeS004G018082E0LogUp - q11EdgeS004G018082E0LogDown) / q11EdgeS004G018082E0LogDown)) + ((q11EdgeS004G018082E0LogK : Rat) * L2.hi))) = N3.frac (1756132657632) 1099511627776 := root129_rup_cert (1756132657632 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G018082E0LogPositive.lo = N3.frac (1756132657629) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G018082E0LogPositive.hi = N3.frac (54879145551) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1756132657629 : Int) * 1099511627776 = (1756132657629 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) + ((q11EdgeS004G018082E0LogK : Rat) * L2.lo))) = q11EdgeS004G018082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1756132657632 : Int) * 34359738368 = (54879145551 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E0LogY * q11EdgeS004G018082E0LogP6) / ((1 : Rat) - (q11EdgeS004G018082E0LogY ^ 2))))) + ((q11EdgeS004G018082E0LogUp - q11EdgeS004G018082E0LogDown) / q11EdgeS004G018082E0LogDown)) + ((q11EdgeS004G018082E0LogK : Rat) * L2.hi))) = q11EdgeS004G018082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G018082E0LogValue : QI := ⟨((1756132657629 : Rat) / 1099511627776), ((54879145551 : Rat) / 34359738368)⟩
theorem q11EdgeS004G018082E0LogValue_exact : logI q11EdgeS004G018082E0LogArgument = q11EdgeS004G018082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082E0LogArgument q11EdgeS004G018082E0LogK q11EdgeS004G018082E0LogPositive q11EdgeS004G018082E0LogValue q11EdgeS004G018082E0LogK_exact q11EdgeS004G018082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E0LogArgument = N3.frac (10043287408890358002470946318617875611453041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (10043287408890358002470946318617875611453041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10043287408890358002470946318617875611453040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082E0LogPositive.lo = N3.frac (1756132657629) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082E0LogPositive.hi = N3.frac (54879145551) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G018082E0LogValue.lo = N3.frac (1756132657629) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082E0LogValue.hi = N3.frac (54879145551) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1756132657629 : Int) * 1099511627776 = (1756132657629 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082E0LogPositive.lo = q11EdgeS004G018082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54879145551 : Int) * 34359738368 = (54879145551 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G018082E0LogPositive.hi = q11EdgeS004G018082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082E0AtanMagnitude : Rat := ((2981568601740247355929 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082E0AtanReduced : Rat := ((1074027970775000000000 : Rat) / 2981568601740247355929)
def q11EdgeS004G018082E0AtanRatio : Rat := ((1314543281359752644071 : Rat) / 13000302377735989423716)
def q11EdgeS004G018082E0AtanDown : Rat := ((111178615779 : Rat) / 1099511627776)
def q11EdgeS004G018082E0AtanUp : Rat := ((27794653945 : Rat) / 274877906944)
def q11EdgeS004G018082E0AtanIndex : Nat := 1
theorem q11EdgeS004G018082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082E0AtanArgument = q11EdgeS004G018082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082E0AtanArgument = N3.frac (2981568601740247355929) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (2981568601740247355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2981568601740247355929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082E0AtanMagnitude = N3.frac (2981568601740247355929) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2981568601740247355929 : Int) * 1074027970775000000000 = (2981568601740247355929 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082E0AtanArgument = q11EdgeS004G018082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082E0AtanMagnitude = q11EdgeS004G018082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G018082E0AtanMagnitude = N3.frac (2981568601740247355929) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (2981568601740247355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907540630965247355928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (2981568601740247355929 : Int) = (1074027970775000000000 : Int) * 1 * (2981568601740247355929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082E0AtanMagnitude) = N3.frac (1074027970775000000000) (2981568601740247355929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082E0AtanReduced = N3.frac (1074027970775000000000) (2981568601740247355929) := rfl
  have hInt14 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 2981568601740247355929 = (1074027970775000000000 : Int) * 2981568601740247355929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082E0AtanMagnitude) = q11EdgeS004G018082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082E0AtanIndex_exact : atIdx q11EdgeS004G018082E0AtanReduced = q11EdgeS004G018082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G018082E0AtanReduced = N3.frac (1074027970775000000000) (2981568601740247355929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2981568601740247355929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2981568601740247355928 rfl
  have hInt12 : (1 : Int) * 2981568601740247355929 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5610655164459752644071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2981568601740247355929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2981568601740247355928 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1074027970775000000000 : Int) * 8 < (3 : Int) * 2981568601740247355929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352482039020742067786 rfl
  have hBridge25 : q11EdgeS004G018082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G018082E0AtanIndex]
theorem q11EdgeS004G018082E0AtanRatio_exact : (q11EdgeS004G018082E0AtanReduced - (q11EdgeS004G018082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082E0AtanReduced * ((q11EdgeS004G018082E0AtanIndex : Rat) / 4)) = q11EdgeS004G018082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G018082E0AtanReduced = N3.frac (1074027970775000000000) (2981568601740247355929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G018082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G018082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11926274406960989423716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 4 - (1 : Int) * 2981568601740247355929) * (11926274406960989423716 : Int) = (1314543281359752644071 : Int) * 2981568601740247355929 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082E0AtanReduced - ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1314543281359752644071) (11926274406960989423716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (2981568601740247355929 : Int) = (268506992693750000000 : Int) * 2981568601740247355929 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082E0AtanReduced * ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (2981568601740247355929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2981568601740247355929 + (268506992693750000000 : Int) * 1) * (2981568601740247355929 : Int) = (3250075594433997355929 : Int) * 1 * 2981568601740247355929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082E0AtanReduced * ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3250075594433997355929) (2981568601740247355929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11926274406960989423716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2981568601740247355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13000302377735989423716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3250075594433997355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1314543281359752644071 : Int) * 2981568601740247355929 * (13000302377735989423716 : Int) = (1314543281359752644071 : Int) * 11926274406960989423716 * (3250075594433997355929 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082E0AtanReduced - ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082E0AtanReduced * ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1314543281359752644071) (13000302377735989423716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082E0AtanRatio = N3.frac (1314543281359752644071) (13000302377735989423716) := rfl
  have hInt35 : (13000302377735989423716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13000302377735989423716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1314543281359752644071 : Int) * 13000302377735989423716 = (1314543281359752644071 : Int) * 13000302377735989423716 := rfl
  have hBridge38 : ((q11EdgeS004G018082E0AtanReduced - ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082E0AtanReduced * ((q11EdgeS004G018082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082E0AtanDown_exact : rdn q11EdgeS004G018082E0AtanRatio = q11EdgeS004G018082E0AtanDown := by
  have hBridge1 : q11EdgeS004G018082E0AtanRatio = N3.frac (1314543281359752644071) (13000302377735989423716) := rfl
  have hInt2 : 0 < (13000302377735989423716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111178615779 : Int) * 13000302377735989423716 ≤ (1314543281359752644071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4736296295496370901332 rfl
  have hInt4 : (1314543281359752644071 : Int) * 1099511627776 < ((111178615779 : Int)+1) * 13000302377735989423716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8264006082239618522383 rfl
  have hBridge5 : (rdn q11EdgeS004G018082E0AtanRatio) = N3.frac (111178615779) 1099511627776 := root129_rdn_cert (111178615779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111178615779 : Int) * 1099511627776 = (111178615779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082E0AtanRatio) = q11EdgeS004G018082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082E0AtanUp_exact : rup q11EdgeS004G018082E0AtanRatio = q11EdgeS004G018082E0AtanUp := by
  have hBridge1 : q11EdgeS004G018082E0AtanRatio = N3.frac (1314543281359752644071) (13000302377735989423716) := rfl
  have hInt2 : 0 < (13000302377735989423716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111178615780 : Int)-1) * 13000302377735989423716 < (1314543281359752644071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4736296295496370901331 rfl
  have hInt4 : (1314543281359752644071 : Int) * 1099511627776 ≤ (111178615780 : Int) * 13000302377735989423716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8264006082239618522384 rfl
  have hBridge5 : (rup q11EdgeS004G018082E0AtanRatio) = N3.frac (111178615780) 1099511627776 := root129_rup_cert (111178615780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082E0AtanUp = N3.frac (27794653945) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111178615780 : Int) * 274877906944 = (27794653945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082E0AtanRatio) = q11EdgeS004G018082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082E0AtanH0 : Rat := ((12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001 : Rat) / (5 * 2 ^ 400))
def q11EdgeS004G018082E0AtanH1 : Rat := ((10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757 : Rat) / (15 * 2 ^ 320))
def q11EdgeS004G018082E0AtanH2 : Rat := ((1754045135387809150690659383552894012954123742263435774006025338201332201 : Rat) / (5 * 2 ^ 240))
def q11EdgeS004G018082E0AtanH3 : Rat := ((1449976414520791857497215016304945006699744502405 : Rat) / (7 * 2 ^ 160))
def q11EdgeS004G018082E0AtanH4 : Rat := ((1198812532209282759252397 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G018082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082E0AtanP1 : Rat := ((12360684606534507776841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082E0AtanP2 : Rat := ((152786523942219139334257362582795508255939281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082E0AtanP3 : Rat := ((1888546034578504134291143841424915159011000663640211052321593991321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082E0AtanP4 : Rat := ((23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082E0AtanP5 : Rat := ((288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082E0AtanP6 : Rat := ((3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082E0AtanH6_exact : hsum (-q11EdgeS004G018082E0AtanDown ^ 2) 6 0 = q11EdgeS004G018082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge8 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (-12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082E0AtanH5_exact : hsum (-q11EdgeS004G018082E0AtanDown ^ 2) 5 1 = q11EdgeS004G018082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge8 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (-12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12360684606534507776841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH6)) = q11EdgeS004G018082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E0AtanDown ^ 2) 5 0 q11EdgeS004G018082E0AtanH6 q11EdgeS004G018082E0AtanH5 q11EdgeS004G018082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_857737f7d49d3dbd : q11EdgeS004G018082E0AtanH4 = N3.frac (1198812532209282759252397) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanH4_exact : hsum (-q11EdgeS004G018082E0AtanDown ^ 2) 4 2 = q11EdgeS004G018082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge8 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (-12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E0AtanH4 = N3.frac (1198812532209282759252397) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_857737f7d49d3dbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-12360684606534507776841 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1123698600594046161531 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH5) = N3.frac (-1123698600594046161531) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1123698600594046161531 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1198812532209282759252397 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH5)) = N3.frac (1198812532209282759252397) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1198812532209282759252397 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1198812532209282759252397 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH5)) = q11EdgeS004G018082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E0AtanDown ^ 2) 4 1 q11EdgeS004G018082E0AtanH5 q11EdgeS004G018082E0AtanH4 q11EdgeS004G018082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2d9f215278b7285e : q11EdgeS004G018082E0AtanH3 = N3.frac (1449976414520791857497215016304945006699744502405) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanH3_exact : hsum (-q11EdgeS004G018082E0AtanDown ^ 2) 3 3 = q11EdgeS004G018082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge8 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (-12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E0AtanH3 = N3.frac (1449976414520791857497215016304945006699744502405) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d9f215278b7285e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E0AtanH4 = N3.frac (1198812532209282759252397) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_857737f7d49d3dbd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-12360684606534507776841 : Int) * (1198812532209282759252397 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1646460401444437243781402344476858993741148653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH4) = N3.frac (-1646460401444437243781402344476858993741148653) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1646460401444437243781402344476858993741148653 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1449976414520791857497215016304945006699744502405 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH4)) = N3.frac (1449976414520791857497215016304945006699744502405) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1449976414520791857497215016304945006699744502405 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1449976414520791857497215016304945006699744502405 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH4)) = q11EdgeS004G018082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E0AtanDown ^ 2) 3 2 q11EdgeS004G018082E0AtanH4 q11EdgeS004G018082E0AtanH3 q11EdgeS004G018082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_59d7d93173aba221 : q11EdgeS004G018082E0AtanH2 = N3.frac (1754045135387809150690659383552894012954123742263435774006025338201332201) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanH2_exact : hsum (-q11EdgeS004G018082E0AtanDown ^ 2) 2 4 = q11EdgeS004G018082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge8 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (-12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E0AtanH2 = N3.frac (1754045135387809150690659383552894012954123742263435774006025338201332201) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59d7d93173aba221
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E0AtanH3 = N3.frac (1449976414520791857497215016304945006699744502405) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d9f215278b7285e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-12360684606534507776841 : Int) * (1449976414520791857497215016304945006699744502405 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-2560385878115035778527623438004900574672030922436636823116172618257515 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH3) = N3.frac (-2560385878115035778527623438004900574672030922436636823116172618257515) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-2560385878115035778527623438004900574672030922436636823116172618257515 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1754045135387809150690659383552894012954123742263435774006025338201332201 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH3)) = N3.frac (1754045135387809150690659383552894012954123742263435774006025338201332201) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1754045135387809150690659383552894012954123742263435774006025338201332201 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1754045135387809150690659383552894012954123742263435774006025338201332201 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH3)) = q11EdgeS004G018082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E0AtanDown ^ 2) 2 3 q11EdgeS004G018082E0AtanH3 q11EdgeS004G018082E0AtanH2 q11EdgeS004G018082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39a8bd67c14eb35a : q11EdgeS004G018082E0AtanH1 = N3.frac (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757) (((15 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanH1_exact : hsum (-q11EdgeS004G018082E0AtanDown ^ 2) 1 5 = q11EdgeS004G018082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge8 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (-12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E0AtanH1 = N3.frac (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39a8bd67c14eb35a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E0AtanH2 = N3.frac (1754045135387809150690659383552894012954123742263435774006025338201332201) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59d7d93173aba221
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-12360684606534507776841 : Int) * (1754045135387809150690659383552894012954123742263435774006025338201332201 : Int) * (((5 * 2 ^ 320 : Nat) : Int) : Int) = (-21681198704154829174802876435780967319478834824010569904826416678077499365653507030421015357041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH2) = N3.frac (-21681198704154829174802876435780967319478834824010569904826416678077499365653507030421015357041) (((5 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 320 : Nat) : Int) + (-21681198704154829174802876435780967319478834824010569904826416678077499365653507030421015357041 : Int) * 3) * (((15 * 2 ^ 320 : Nat) : Int) : Int) = (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757 : Int) * 3 * ((5 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH2)) = N3.frac (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757) (((15 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757 : Int) * ((15 * 2 ^ 320 : Nat) : Int) = (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757 : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH2)) = q11EdgeS004G018082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E0AtanDown ^ 2) 1 4 q11EdgeS004G018082E0AtanH2 q11EdgeS004G018082E0AtanH1 q11EdgeS004G018082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8cb28ec75d536090 : q11EdgeS004G018082E0AtanH0 = N3.frac (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001) (((5 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanH0_exact : hsum (-q11EdgeS004G018082E0AtanDown ^ 2) 0 6 = q11EdgeS004G018082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge8 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (-12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E0AtanH0 = N3.frac (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cb28ec75d536090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E0AtanH1 = N3.frac (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39a8bd67c14eb35a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-12360684606534507776841 : Int) * (10614891583492085924450699901540417671055086107311232140020728789076866130806242229023547388611757 : Int) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (-43735775665367777436962547420564082760633266955102885358037136770424795567495194136413034218228517713813007771781639879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH1) = N3.frac (-43735775665367777436962547420564082760633266955102885358037136770424795567495194136413034218228517713813007771781639879) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 400 : Nat) : Int) + (-43735775665367777436962547420564082760633266955102885358037136770424795567495194136413034218228517713813007771781639879 : Int) * 1) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001 : Int) * 1 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH1)) = N3.frac (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001 : Int) * ((5 * 2 ^ 400 : Nat) : Int) = (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001 : Int) * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082E0AtanDown ^ 2)) * q11EdgeS004G018082E0AtanH1)) = q11EdgeS004G018082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E0AtanDown ^ 2) 0 5 q11EdgeS004G018082E0AtanH1 q11EdgeS004G018082E0AtanH0 q11EdgeS004G018082E0AtanH1_exact hBridge33
theorem q11EdgeS004G018082E0AtanP0_exact : (q11EdgeS004G018082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c55ea0d1e463cb4 : q11EdgeS004G018082E0AtanP1 = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanP1_exact : (q11EdgeS004G018082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G018082E0AtanP1 = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c55ea0d1e463cb4
  have hBridge2 : q11EdgeS004G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge10 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12360684606534507776841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0AtanP0 * (q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12360684606534507776841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12360684606534507776841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E0AtanP0 * (q11EdgeS004G018082E0AtanDown ^ 2)) = q11EdgeS004G018082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0AtanDown ^ 2) 0 q11EdgeS004G018082E0AtanP0 q11EdgeS004G018082E0AtanP1 q11EdgeS004G018082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c9e800c62f3b5afa : q11EdgeS004G018082E0AtanP2 = N3.frac (152786523942219139334257362582795508255939281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanP2_exact : (q11EdgeS004G018082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G018082E0AtanP2 = N3.frac (152786523942219139334257362582795508255939281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c9e800c62f3b5afa
  have hBridge2 : q11EdgeS004G018082E0AtanP1 = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c55ea0d1e463cb4
  have hBridge3 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge10 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12360684606534507776841 : Int) * (12360684606534507776841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (152786523942219139334257362582795508255939281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0AtanP1 * (q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (152786523942219139334257362582795508255939281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152786523942219139334257362582795508255939281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (152786523942219139334257362582795508255939281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E0AtanP1 * (q11EdgeS004G018082E0AtanDown ^ 2)) = q11EdgeS004G018082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0AtanDown ^ 2) 1 q11EdgeS004G018082E0AtanP1 q11EdgeS004G018082E0AtanP2 q11EdgeS004G018082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4943f809140d6527 : q11EdgeS004G018082E0AtanP3 = N3.frac (1888546034578504134291143841424915159011000663640211052321593991321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanP3_exact : (q11EdgeS004G018082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G018082E0AtanP3 = N3.frac (1888546034578504134291143841424915159011000663640211052321593991321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4943f809140d6527
  have hBridge2 : q11EdgeS004G018082E0AtanP2 = N3.frac (152786523942219139334257362582795508255939281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c9e800c62f3b5afa
  have hBridge3 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge10 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152786523942219139334257362582795508255939281 : Int) * (12360684606534507776841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1888546034578504134291143841424915159011000663640211052321593991321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0AtanP2 * (q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (1888546034578504134291143841424915159011000663640211052321593991321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1888546034578504134291143841424915159011000663640211052321593991321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1888546034578504134291143841424915159011000663640211052321593991321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E0AtanP2 * (q11EdgeS004G018082E0AtanDown ^ 2)) = q11EdgeS004G018082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0AtanDown ^ 2) 2 q11EdgeS004G018082E0AtanP2 q11EdgeS004G018082E0AtanP3 q11EdgeS004G018082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9513afaa768b4b2 : q11EdgeS004G018082E0AtanP4 = N3.frac (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanP4_exact : (q11EdgeS004G018082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G018082E0AtanP4 = N3.frac (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9513afaa768b4b2
  have hBridge2 : q11EdgeS004G018082E0AtanP3 = N3.frac (1888546034578504134291143841424915159011000663640211052321593991321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4943f809140d6527
  have hBridge3 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge10 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1888546034578504134291143841424915159011000663640211052321593991321 : Int) * (12360684606534507776841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0AtanP3 * (q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E0AtanP3 * (q11EdgeS004G018082E0AtanDown ^ 2)) = q11EdgeS004G018082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0AtanDown ^ 2) 3 q11EdgeS004G018082E0AtanP3 q11EdgeS004G018082E0AtanP4 q11EdgeS004G018082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96ddcc3ec351ced3 : q11EdgeS004G018082E0AtanP5 = N3.frac (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanP5_exact : (q11EdgeS004G018082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G018082E0AtanP5 = N3.frac (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96ddcc3ec351ced3
  have hBridge2 : q11EdgeS004G018082E0AtanP4 = N3.frac (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9513afaa768b4b2
  have hBridge3 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge10 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23343721898346302293644340960139940518958298130983350650007692241772034640604411558796961 : Int) * (12360684606534507776841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0AtanP4 * (q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E0AtanP4 * (q11EdgeS004G018082E0AtanDown ^ 2)) = q11EdgeS004G018082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0AtanDown ^ 2) 4 q11EdgeS004G018082E0AtanP4 q11EdgeS004G018082E0AtanP5 q11EdgeS004G018082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_052f429330a6abac : q11EdgeS004G018082E0AtanP6 = N3.frac (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanP6_exact : (q11EdgeS004G018082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G018082E0AtanP6 = N3.frac (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_052f429330a6abac
  have hBridge2 : q11EdgeS004G018082E0AtanP5 = N3.frac (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96ddcc3ec351ced3
  have hBridge3 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111178615779 : Int) * (111178615779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12360684606534507776841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E0AtanDown ^ 2) = (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanDown) := pow_two q11EdgeS004G018082E0AtanDown
  have hBridge10 : (q11EdgeS004G018082E0AtanDown ^ 2) = N3.frac (12360684606534507776841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288544383928111636513151747178325798228988481866642849769030971451577982603116186200584764163111932980616980201 : Int) * (12360684606534507776841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E0AtanP5 * (q11EdgeS004G018082E0AtanDown ^ 2)) = N3.frac (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E0AtanP5 * (q11EdgeS004G018082E0AtanDown ^ 2)) = q11EdgeS004G018082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E0AtanDown ^ 2) 5 q11EdgeS004G018082E0AtanP5 q11EdgeS004G018082E0AtanP6 q11EdgeS004G018082E0AtanP5_exact hBridge19
def q11EdgeS004G018082E0AtanSeries : QI := ⟨((22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657 : Rat) / (65 * 2 ^ 520)), ((22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS004G018082E0AtanShifted : QI := ⟨((7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993 : Rat) / (6198883056640625 * 2 ^ 520)), ((7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631 : Rat) / (6198883056640625 * 2 ^ 520))⟩
def q11EdgeS004G018082E0AtanPositive : QI := ⟨((26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489 : Rat) / (6198883056640625 * 2 ^ 520)), ((26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847 : Rat) / (6198883056640625 * 2 ^ 520))⟩
def q11EdgeS004G018082E0AtanValue : QI := ⟨((336737482495 : Rat) / 274877906944), ((673474964991 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_066acd7346566479 : q11EdgeS004G018082E0AtanSeries.lo = N3.frac (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8eeb496307f4c86 : q11EdgeS004G018082E0AtanSeries.hi = N3.frac (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanSeries_exact : atser q11EdgeS004G018082E0AtanRatio = q11EdgeS004G018082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082E0AtanRatio q11EdgeS004G018082E0AtanDown q11EdgeS004G018082E0AtanUp q11EdgeS004G018082E0AtanH0 q11EdgeS004G018082E0AtanP6 q11EdgeS004G018082E0AtanSeries
    q11EdgeS004G018082E0AtanDown_exact q11EdgeS004G018082E0AtanUp_exact q11EdgeS004G018082E0AtanH0_exact q11EdgeS004G018082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E0AtanDown = N3.frac (111178615779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082E0AtanUp = N3.frac (27794653945) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G018082E0AtanH0 = N3.frac (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cb28ec75d536090
  have hBridge7 : q11EdgeS004G018082E0AtanP6 = N3.frac (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_052f429330a6abac
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111178615779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111178615779 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (111178615779 : Int) * (12867513614769175170842633312594495288887895697191014678795259645932813314516710779011813732182460639465702852091955827001 : Int) * (((5 * 2 ^ 440 : Nat) : Int) : Int) = (1430592352207473546091859812733529393353692963921827150544927270781707831543188870774622216232229798557948021240916023266784372848779 : Int) * 1099511627776 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanH0) = N3.frac (1430592352207473546091859812733529393353692963921827150544927270781707831543188870774622216232229798557948021240916023266784372848779) (((5 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111178615779 : Int) * (3566606124722192533270953239485042652464081807952095786522766695824938938852331536561533129314015307835417250750415254637771423325041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (396530331975516796770993984313782928875731178924329724287619484911178249728799343121699382575182429749558262689328917020073236894680691968421939 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanP6) = N3.frac (396530331975516796770993984313782928875731178924329724287619484911178249728799343121699382575182429749558262689328917020073236894680691968421939) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (396530331975516796770993984313782928875731178924329724287619484911178249728799343121699382575182429749558262689328917020073236894680691968421939 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (396530331975516796770993984313782928875731178924329724287619484911178249728799343121699382575182429749558262689328917020073236894680691968421939 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanP6) / (13 : Rat)) = N3.frac (396530331975516796770993984313782928875731178924329724287619484911178249728799343121699382575182429749558262689328917020073236894680691968421939) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((1430592352207473546091859812733529393353692963921827150544927270781707831543188870774622216232229798557948021240916023266784372848779 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (396530331975516796770993984313782928875731178924329724287619484911178249728799343121699382575182429749558262689328917020073236894680691968421939 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanH0) - ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanP6) / (13 : Rat))) = N3.frac (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((1430592352207473546091859812733529393353692963921827150544927270781707831543188870774622216232229798557948021240916023266784372848779 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (396530331975516796770993984313782928875731178924329724287619484911178249728799343121699382575182429749558262689328917020073236894680691968421939 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (22483240415050905399966248790689569756209690042094884314126818871057792540016432933765723448014016621474273557810395405444761478350546537375257607932111778047 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanH0) + ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanP6) / (13 : Rat))) = N3.frac (22483240415050905399966248790689569756209690042094884314126818871057792540016432933765723448014016621474273557810395405444761478350546537375257607932111778047) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27794653945 : Int) * 1099511627776 - (111178615779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G018082E0AtanUp - q11EdgeS004G018082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((22483240415050905399966248790689569756209690042094884314126818871057792540016432933765723448014016621474273557810395405444761478350546537375257607932111778047 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 520 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487 : Int) * ((65 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanH0) + ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G018082E0AtanUp - q11EdgeS004G018082E0AtanDown)) = N3.frac (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082E0AtanSeries.lo = N3.frac (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_066acd7346566479
  have hBridge52 : q11EdgeS004G018082E0AtanSeries.hi = N3.frac (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8eeb496307f4c86
  have hInt53 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanH0) - ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanP6) / (13 : Rat))) = q11EdgeS004G018082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanH0) + ((q11EdgeS004G018082E0AtanDown * q11EdgeS004G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G018082E0AtanUp - q11EdgeS004G018082E0AtanDown)) = q11EdgeS004G018082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58003b8e8a202230 : q11EdgeS004G018082E0AtanShifted.lo = N3.frac (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcd7d8a1a5c0f7cd : q11EdgeS004G018082E0AtanShifted.hi = N3.frac (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanShifted_exact : atanS q11EdgeS004G018082E0AtanReduced = q11EdgeS004G018082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082E0AtanReduced q11EdgeS004G018082E0AtanRatio q11EdgeS004G018082E0AtanIndex q11EdgeS004G018082E0AtanSeries q11EdgeS004G018082E0AtanShifted
    q11EdgeS004G018082E0AtanIndex_exact q11EdgeS004G018082E0AtanRatio_exact q11EdgeS004G018082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082E0AtanSeries.lo = N3.frac (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_066acd7346566479
  have hBridge9 : q11EdgeS004G018082E0AtanSeries.hi = N3.frac (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8eeb496307f4c86
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt12 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt13 : ((244978663126864154172 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (22483240415046940096646493622721859816366552212806127002337575573814916345167321151268435454582799627648521733512899822817868189180345805006310801012427558657 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993 : Int) * 1000000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G018082E0AtanSeries.lo) = N3.frac (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt17 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt18 : ((244978663126864154174 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (22483240415253819055736788285729373576146245851968543193400041995863637742392082096789008213321836518173400535935784155967652908838750655794411346477020639487 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631 : Int) * 1000000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G018082E0AtanSeries.hi) = N3.frac (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082E0AtanShifted.lo = N3.frac (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58003b8e8a202230
  have hBridge21 : q11EdgeS004G018082E0AtanShifted.hi = N3.frac (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd7d8a1a5c0f7cd
  have hInt22 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt23 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt24 : (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G018082E0AtanSeries.lo) = q11EdgeS004G018082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt27 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt28 : (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G018082E0AtanSeries.hi) = q11EdgeS004G018082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e906d894eb2a9feb : q11EdgeS004G018082E0AtanPositive.lo = N3.frac (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bc85024e89aa39b : q11EdgeS004G018082E0AtanPositive.hi = N3.frac (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E0AtanPositive_exact : atanP q11EdgeS004G018082E0AtanMagnitude = q11EdgeS004G018082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082E0AtanMagnitude q11EdgeS004G018082E0AtanReduced q11EdgeS004G018082E0AtanShifted q11EdgeS004G018082E0AtanPositive
    q11EdgeS004G018082E0AtanReduced_exact q11EdgeS004G018082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E0AtanMagnitude = N3.frac (2981568601740247355929) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (2981568601740247355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907540630965247355928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082E0AtanShifted.lo = N3.frac (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58003b8e8a202230
  have hBridge24 : q11EdgeS004G018082E0AtanShifted.hi = N3.frac (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd7d8a1a5c0f7cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt32 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt33 : ((157079632679489661923 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) - (7356589450955250885325510877345932869733503824588273455114959972608250139811093027369736877018663566231521925628322537664906006087048217098563679527723156438377256353319631 : Int) * 100000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489 : Int) * 100000000000000000000 * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082E0AtanShifted.hi) = N3.frac (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt42 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt43 : ((314159265358979323847 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) - (7356589450935521370294029467232025685966803347836687804653288170415749429434792113523946675291761125787257973462158246357141096352431831966678773265842790811296595357938993 : Int) * 200000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847 : Int) * 200000000000000000000 * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082E0AtanShifted.lo) = N3.frac (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082E0AtanPositive.lo = N3.frac (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e906d894eb2a9feb
  have hBridge46 : q11EdgeS004G018082E0AtanPositive.hi = N3.frac (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc85024e89aa39b
  have hInt47 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt48 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt49 : (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082E0AtanShifted.hi) = q11EdgeS004G018082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt52 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt53 : (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082E0AtanShifted.lo) = q11EdgeS004G018082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082E0AtanValue_exact : atanI q11EdgeS004G018082E0AtanArgument = q11EdgeS004G018082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082E0AtanArgument q11EdgeS004G018082E0AtanMagnitude q11EdgeS004G018082E0AtanPositive q11EdgeS004G018082E0AtanValue
    q11EdgeS004G018082E0AtanMagnitude_exact q11EdgeS004G018082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E0AtanArgument = N3.frac (2981568601740247355929) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (2981568601740247355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2981568601740247355929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082E0AtanPositive.lo = N3.frac (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e906d894eb2a9feb
  have hBridge10 : q11EdgeS004G018082E0AtanPositive.hi = N3.frac (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bc85024e89aa39b
  have hInt11 : 0 < ((6198883056640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt12 : (1346949929980 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) ≤ (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15389533824985176824400834533488269846600946900004224259487851832621750686909446516423088669742079504772267388828560791692012003632545729346023061574426990004267239776190464 rfl
  have hInt13 : (26065305178857875997752365930540644990193527652946974103164668204408513430441001709439218314467465368092687058495563601455193871921223204845309007310105045788873710071133489 : Int) * 1099511627776 < ((1346949929980 : Int)+1) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5887505126339745330684898495891124642807226399275696872153542060003118989720938090318166930376297516708496058000579669867900163915709325500612367756517009995732760223809535 rfl
  have hBridge14 : (rdn q11EdgeS004G018082E0AtanPositive.lo) = N3.frac (1346949929980) 1099511627776 := root129_rdn_cert (1346949929980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6198883056640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt16 : ((1346949929982 : Int)-1) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) < (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15805326178127198446464124655887680774799485259532957330652232166499477174367959952878426201138314970410967393943407697245412900567403315027495573363200942587759204103094271 rfl
  have hInt17 : (26065305178877605512890232535411176784735656794845456726073380873097413746475509592748132864577519731570657288662319777870362598889985292284993474409726686690187548213168847 : Int) * 1099511627776 ≤ (1346949929982 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5471712773197723708621608373491713714608688039746963800989161726125392502262424653862829398980062051069796052885732764314499266980851739819139855967743057412240795896905728 rfl
  have hBridge18 : (rup q11EdgeS004G018082E0AtanPositive.hi) = N3.frac (1346949929982) 1099511627776 := root129_rup_cert (1346949929982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082E0AtanValue.lo = N3.frac (336737482495) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G018082E0AtanValue.hi = N3.frac (673474964991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1346949929980 : Int) * 274877906944 = (336737482495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082E0AtanPositive.lo) = q11EdgeS004G018082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1346949929982 : Int) * 549755813888 = (673474964991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082E0AtanPositive.hi) = q11EdgeS004G018082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082E0 : EV := ⟨⟨((275743866919 : Rat) / 549755813888), ((137871933461 : Rat) / 274877906944)⟩, ⟨((1756132657629 : Rat) / 2199023255552), ((54879145551 : Rat) / 68719476736)⟩, ⟨((336737482495 : Rat) / 274877906944), ((673474964991 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G018082E0AtU_exact : edge q11EdgeS004G018082E0U q11EdgeS004G018082Y = q11EdgeS004G018082E0 := by
  refine q11Edge082_exact q11EdgeS004G018082E0U q11EdgeS004G018082Y q11EdgeS004G018082E0LogArgument q11EdgeS004G018082E0AtanArgument q11EdgeS004G018082E0LogValue q11EdgeS004G018082E0AtanValue q11EdgeS004G018082E0
    q11EdgeS004G018082E0LogArgument_exact q11EdgeS004G018082E0AtanArgument_exact q11EdgeS004G018082E0LogValue_exact q11EdgeS004G018082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E0U = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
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
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (2981568601740247355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2981568601740247355929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082E0LogValue.lo = N3.frac (1756132657629) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082E0LogValue.hi = N3.frac (54879145551) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1756132657629 : Int) * (2199023255552 : Int) = (1756132657629 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.lo) = N3.frac (1756132657629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (54879145551 : Int) * (68719476736 : Int) = (54879145551 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.hi) = N3.frac (54879145551) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082E0AtanValue.lo = N3.frac (336737482495) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G018082E0AtanValue.hi = N3.frac (673474964991) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1756132657629 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-442890597923 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.lo) - (1 : Rat)) = N3.frac (-442890597923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2981568601740247355929 : Int) * (-442890597923 : Int) * (3135751502528899645134822440960000 : Int) = (-1320508700773181209801314609135467 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1320508700773181209801314609135467) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (336737482495 : Int) * (1224902930675351423880790016 : Int) = (1130204609399959169011328125 : Int) * 285194937762653321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.lo) = N3.frac (1130204609399959169011328125) (1224902930675351423880790016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1320508700773181209801314609135467 : Int) * 1224902930675351423880790016 + (1130204609399959169011328125 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (1572815099290714262867685390864533 : Int) * 3135751502528899645134822440960000 * 1224902930675351423880790016 := rfl
  have hBridge57 : ((q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.lo)) = N3.frac (1572815099290714262867685390864533) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((54879145551 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-13840331185 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.hi) - (1 : Rat)) = N3.frac (-13840331185) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (19598446890805622782092640256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2981568601740247355929 : Int) * (-13840331185 : Int) * (19598446890805622782092640256000 : Int) = (-8253179379776478149975586669173 : Int) * 1425974688813266605000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.hi) - (1 : Rat))) = N3.frac (-8253179379776478149975586669173) (19598446890805622782092640256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (673474964991 : Int) * (2449805861350702847761580032 : Int) = (2260409218803274675431328125 : Int) * 285194937762653321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.hi) = N3.frac (2260409218803274675431328125) (2449805861350702847761580032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19598446890805622782092640256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (19598446890805622782092640256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8253179379776478149975586669173 : Int) * 2449805861350702847761580032 + (2260409218803274675431328125 : Int) * 19598446890805622782092640256000) * (19598446890805622782092640256000 : Int) = (9830094370649719253475038330827 : Int) * 19598446890805622782092640256000 * 2449805861350702847761580032 := rfl
  have hBridge77 : ((q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.hi)) = N3.frac (9830094370649719253475038330827) (19598446890805622782092640256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (551487733838 : Int) * 3135751502528899645134822440960000 ≤ (1572815099290714262867685390864533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3037910808223107873379529531588608 rfl
  have hInt80 : (1572815099290714262867685390864533 : Int) * 1099511627776 < ((551487733838 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97840694305791771755292909371391 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.lo))) = N3.frac (551487733838) 1099511627776 := root129_rdn_cert (551487733838 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19598446890805622782092640256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((551487733844 : Int)-1) * 19598446890805622782092640256000 < (9830094370649719253475038330827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11984914407183763641513386442751 rfl
  have hInt84 : (9830094370649719253475038330827 : Int) * 1099511627776 ≤ (551487733844 : Int) * 19598446890805622782092640256000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7613532483621859140579253813248 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.hi))) = N3.frac (551487733844) 1099511627776 := root129_rup_cert (551487733844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082E0.g.lo = N3.frac (275743866919) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (551487733838 : Int) * 549755813888 = (275743866919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.lo))) = q11EdgeS004G018082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082E0.g.hi = N3.frac (137871933461) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (551487733844 : Int) * 274877906944 = (137871933461 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E0AtanValue.hi))) = q11EdgeS004G018082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082E0.l.lo = N3.frac (1756132657629) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1756132657629 : Int) * 2199023255552 = (1756132657629 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.lo) = q11EdgeS004G018082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082E0.l.hi = N3.frac (54879145551) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (54879145551 : Int) * 68719476736 = (54879145551 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E0LogValue.hi) = q11EdgeS004G018082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082E0.a.lo = N3.frac (336737482495) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (336737482495 : Int) * 274877906944 = (336737482495 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G018082E0AtanValue.lo = q11EdgeS004G018082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082E0.a.hi = N3.frac (673474964991) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (673474964991 : Int) * 549755813888 = (673474964991 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G018082E0AtanValue.hi = q11EdgeS004G018082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082E0_exact : edge (q11EdgeS004G018082X) q11EdgeS004G018082Y = q11EdgeS004G018082E0 := by
  rw [q11EdgeS004G018082E0U_exact]
  exact q11EdgeS004G018082E0AtU_exact

end Li2Lean.P0.Q11Data
end
