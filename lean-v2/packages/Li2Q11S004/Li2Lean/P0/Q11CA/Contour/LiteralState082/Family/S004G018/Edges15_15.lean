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
def q11EdgeS004G018082E2U : Rat := ((129619224113714145929 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082E2LogArgument : Rat := ((1170337225266905508819835385176361907273041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082E2AtanArgument : Rat := ((129619224113714145929 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082E2U_exact : q11EdgeS004G018082X - 2 = q11EdgeS004G018082E2U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 1 - (2 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (129619224113714145929 : Int) * 1425974688813266605000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082X - (2 : Rat)) = N3.frac (129619224113714145929) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082E2U = N3.frac (129619224113714145929) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129619224113714145929 : Int) * 1425974688813266605000 = (129619224113714145929 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X - (2 : Rat)) = q11EdgeS004G018082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082E2LogArgument_exact : q11EdgeS004G018082E2U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082E2LogArgument := by
  have hBridge1 : q11EdgeS004G018082E2U = N3.frac (129619224113714145929) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129619224113714145929 : Int) * (129619224113714145929 : Int) * (2033403813136092531312791050808226025000000 : Int) = (16801143259841254719210385176361907273041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082E2U * q11EdgeS004G018082E2U) = N3.frac (16801143259841254719210385176361907273041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2U ^ 2) = (q11EdgeS004G018082E2U * q11EdgeS004G018082E2U) := pow_two q11EdgeS004G018082E2U
  have hBridge8 : (q11EdgeS004G018082E2U ^ 2) = N3.frac (16801143259841254719210385176361907273041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16801143259841254719210385176361907273041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (1170337225266905508819835385176361907273041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082E2U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (1170337225266905508819835385176361907273041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082E2LogArgument = N3.frac (1170337225266905508819835385176361907273041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1170337225266905508819835385176361907273041 : Int) * 2033403813136092531312791050808226025000000 = (1170337225266905508819835385176361907273041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082E2U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082E2AtanArgument_exact : q11EdgeS004G018082E2U / q11EdgeS004G018082Y = q11EdgeS004G018082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G018082E2U = N3.frac (129619224113714145929) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129619224113714145929 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (129619224113714145929 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082E2U / q11EdgeS004G018082Y) = N3.frac (129619224113714145929) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082E2AtanArgument = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129619224113714145929 : Int) * 1074027970775000000000 = (129619224113714145929 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082E2U / q11EdgeS004G018082Y) = q11EdgeS004G018082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082E2LogK : Int := -1
def q11EdgeS004G018082E2LogDown : Rat := ((1265660445099 : Rat) / 1099511627776)
def q11EdgeS004G018082E2LogUp : Rat := ((316415111275 : Rat) / 274877906944)
def q11EdgeS004G018082E2LogY : Rat := ((166148817323 : Rat) / 2365172072875)
theorem q11EdgeS004G018082E2LogK_exact : logRed q11EdgeS004G018082E2LogArgument = q11EdgeS004G018082E2LogK := by
  have hBridge1 : q11EdgeS004G018082E2LogArgument = N3.frac (1170337225266905508819835385176361907273041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (246718292821105018792500907784604282264561 : Int) * 1170337225266905508819835385176361907273041 + (-142000128246791471767501659869539472272865 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082E2LogArgument.num = (1170337225266905508819835385176361907273041 : Int) ∧ q11EdgeS004G018082E2LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (246718292821105018792500907784604282264561) (-142000128246791471767501659869539472272865) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1170337225266905508819835385176361907273041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1170337225266905508819835385176361907273041 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1170337225266905508819835385176361907273041 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1016701906568046265656395525404113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170337225266905508819835385176361907273041 : Int) * 2 * (1016701906568046265656395525404113012500000 : Int) = (1170337225266905508819835385176361907273041 : Int) * 2033403813136092531312791050808226025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G018082E2LogArgument / pow2z (-1 : Int)) = N3.frac (1170337225266905508819835385176361907273041) (1016701906568046265656395525404113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (1016701906568046265656395525404113012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016701906568046265656395525404113012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (1170337225266905508819835385176361907273041 : Int) * 3 ≤ (4 : Int) * 1016701906568046265656395525404113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555795950471468536166075946087366328180877 rfl
  have hBridge43 : (q11EdgeS004G018082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (1016701906568046265656395525404113012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016701906568046265656395525404113012499999 rfl
  have hInt46 : (2 : Int) * 1016701906568046265656395525404113012500000 ≤ (1170337225266905508819835385176361907273041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1477607862664623995146715104720859696819123 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (139 : Int) - 140 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G018082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1170337225266905508819835385176361907273041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G018082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G018082E2LogDown_exact : rdn (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK) = q11EdgeS004G018082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G018082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G018082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G018082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G018082E2LogArgument = N3.frac (1170337225266905508819835385176361907273041) (2033403813136092531312791050808226025000000) := rfl
  have hInt11 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1016701906568046265656395525404113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1170337225266905508819835385176361907273041 : Int) * 2 * (1016701906568046265656395525404113012500000 : Int) = (1170337225266905508819835385176361907273041 : Int) * 2033403813136092531312791050808226025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK) = N3.frac (1170337225266905508819835385176361907273041) (1016701906568046265656395525404113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1016701906568046265656395525404113012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1265660445099 : Int) * 1016701906568046265656395525404113012500000 ≤ (1170337225266905508819835385176361907273041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147123943380370992663984257413532454086816 rfl
  have hInt19 : (1170337225266905508819835385176361907273041 : Int) * 1099511627776 < ((1265660445099 : Int)+1) * 1016701906568046265656395525404113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869577963187675272992411267990580558413183 rfl
  have hBridge20 : (rdn (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK)) = N3.frac (1265660445099) 1099511627776 := root129_rdn_cert (1265660445099 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G018082E2LogDown = N3.frac (1265660445099) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1265660445099 : Int) * 1099511627776 = (1265660445099 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK)) = q11EdgeS004G018082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G018082E2LogUp_exact : rup (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK) = q11EdgeS004G018082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G018082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G018082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G018082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G018082E2LogArgument = N3.frac (1170337225266905508819835385176361907273041) (2033403813136092531312791050808226025000000) := rfl
  have hInt18 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1016701906568046265656395525404113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170337225266905508819835385176361907273041 : Int) * 2 * (1016701906568046265656395525404113012500000 : Int) = (1170337225266905508819835385176361907273041 : Int) * 2033403813136092531312791050808226025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK) = N3.frac (1170337225266905508819835385176361907273041) (1016701906568046265656395525404113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1016701906568046265656395525404113012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1265660445100 : Int)-1) * 1016701906568046265656395525404113012500000 < (1170337225266905508819835385176361907273041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147123943380370992663984257413532454086815 rfl
  have hInt26 : (1170337225266905508819835385176361907273041 : Int) * 1099511627776 ≤ (1265660445100 : Int) * 1016701906568046265656395525404113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869577963187675272992411267990580558413184 rfl
  have hBridge27 : (rup (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK)) = N3.frac (1265660445100) 1099511627776 := root129_rup_cert (1265660445100 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G018082E2LogUp = N3.frac (316415111275) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1265660445100 : Int) * 274877906944 = (316415111275 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G018082E2LogArgument / pow2z q11EdgeS004G018082E2LogK)) = q11EdgeS004G018082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G018082E2LogY_exact : logCoordinate q11EdgeS004G018082E2LogDown = q11EdgeS004G018082E2LogY := by
  have hBridge1 : q11EdgeS004G018082E2LogDown = N3.frac (1265660445099) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1265660445099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (166148817323 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082E2LogDown - (1 : Rat)) = N3.frac (166148817323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1265660445099 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2365172072875 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082E2LogDown + (1 : Rat)) = N3.frac (2365172072875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166148817323 : Int) * 1099511627776 * (2365172072875 : Int) = (166148817323 : Int) * 1099511627776 * (2365172072875 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082E2LogDown - (1 : Rat)) / (q11EdgeS004G018082E2LogDown + (1 : Rat))) = N3.frac (166148817323) (2365172072875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082E2LogDown = ((q11EdgeS004G018082E2LogDown - (1 : Rat)) / (q11EdgeS004G018082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082E2LogDown = N3.frac (166148817323) (2365172072875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt23 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166148817323 : Int) * 2365172072875 = (166148817323 : Int) * 2365172072875 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082E2LogDown = q11EdgeS004G018082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082E2LogH0 : Rat := ((3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012 : Rat) / 3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125)
def q11EdgeS004G018082E2LogH1 : Rat := ((226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103 : Rat) / 678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125)
def q11EdgeS004G018082E2LogH2 : Rat := ((24348583198783937993545591234272295020264601417452774521791411267663431940832 : Rat) / 121313655334988508315529216252790562598900466438422965306776564472198486328125)
def q11EdgeS004G018082E2LogH3 : Rat := ((3109972688270614221785264463128715766559533355813183 : Rat) / 21686237217796410369220571309762181628164661376953125)
def q11EdgeS004G018082E2LogH4 : Rat := ((61782877142866552042398836 : Rat) / 553809854496474606765796875)
def q11EdgeS004G018082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082E2LogP1 : Rat := ((27605429497831624886329 : Rat) / 5594038934307824310765625)
def q11EdgeS004G018082E2LogP2 : Rat := ((762059737759752397344703297244587722171096241 : Rat) / 31293271598551818714603999003985832075273681640625)
def q11EdgeS004G018082E2LogP3 : Rat := ((21036986363862901371866298515021874850227282815488227721510944189289 : Rat) / 175055779704168121667430326483103264933478306548950887888566471099853515625)
def q11EdgeS004G018082E2LogP4 : Rat := ((580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081 : Rat) / 979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625)
def q11EdgeS004G018082E2LogP5 : Rat := ((16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649 : Rat) / 5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625)
def q11EdgeS004G018082E2LogP6 : Rat := ((442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521 : Rat) / 30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625)
theorem q11EdgeS004G018082E2LogH6_exact : hsum (q11EdgeS004G018082E2LogY ^ 2) 6 0 = q11EdgeS004G018082E2LogH6 := by
  have hBridge1 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt2 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge6 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge8 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082E2LogH5_exact : hsum (q11EdgeS004G018082E2LogY ^ 2) 5 1 = q11EdgeS004G018082E2LogH5 := by
  have hBridge1 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt2 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge6 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge8 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27605429497831624886329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5594038934307824310765625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH6)) = q11EdgeS004G018082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 5 0 q11EdgeS004G018082E2LogH6 q11EdgeS004G018082E2LogH5 q11EdgeS004G018082E2LogH6_exact hBridge32
theorem q11EdgeS004G018082E2LogH4_exact : hsum (q11EdgeS004G018082E2LogY ^ 2) 4 2 = q11EdgeS004G018082E2LogH4 := by
  have hBridge1 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt2 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge6 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge8 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E2LogH4 = N3.frac (61782877142866552042398836) (553809854496474606765796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61534428277386067418421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27605429497831624886329 : Int) * (1 : Int) * (61534428277386067418421875 : Int) = (27605429497831624886329 : Int) * 5594038934307824310765625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH5) = N3.frac (27605429497831624886329) (61534428277386067418421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61534428277386067418421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (553809854496474606765796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61534428277386067418421875 + (27605429497831624886329 : Int) * 9) * (553809854496474606765796875 : Int) = (61782877142866552042398836 : Int) * 9 * 61534428277386067418421875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH5)) = N3.frac (61782877142866552042398836) (553809854496474606765796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (553809854496474606765796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553809854496474606765796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61782877142866552042398836 : Int) * 553809854496474606765796875 = (61782877142866552042398836 : Int) * 553809854496474606765796875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH5)) = q11EdgeS004G018082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 4 1 q11EdgeS004G018082E2LogH5 q11EdgeS004G018082E2LogH4 q11EdgeS004G018082E2LogH5_exact hBridge32
theorem q11EdgeS004G018082E2LogH3_exact : hsum (q11EdgeS004G018082E2LogY ^ 2) 3 3 = q11EdgeS004G018082E2LogH3 := by
  have hBridge1 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt2 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge6 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge8 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E2LogH3 = N3.frac (3109972688270614221785264463128715766559533355813183) (21686237217796410369220571309762181628164661376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E2LogH4 = N3.frac (61782877142866552042398836) (553809854496474606765796875) := rfl
  have hInt19 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553809854496474606765796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3098033888256630052745795901394597375452094482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27605429497831624886329 : Int) * (61782877142866552042398836 : Int) * (3098033888256630052745795901394597375452094482421875 : Int) = (1705542859140595577066937390588341586776981913044 : Int) * 5594038934307824310765625 * 553809854496474606765796875 := rfl
  have hBridge23 : ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH4) = N3.frac (1705542859140595577066937390588341586776981913044) (3098033888256630052745795901394597375452094482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3098033888256630052745795901394597375452094482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21686237217796410369220571309762181628164661376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3098033888256630052745795901394597375452094482421875 + (1705542859140595577066937390588341586776981913044 : Int) * 7) * (21686237217796410369220571309762181628164661376953125 : Int) = (3109972688270614221785264463128715766559533355813183 : Int) * 7 * 3098033888256630052745795901394597375452094482421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH4)) = N3.frac (3109972688270614221785264463128715766559533355813183) (21686237217796410369220571309762181628164661376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21686237217796410369220571309762181628164661376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21686237217796410369220571309762181628164661376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3109972688270614221785264463128715766559533355813183 : Int) * 21686237217796410369220571309762181628164661376953125 = (3109972688270614221785264463128715766559533355813183 : Int) * 21686237217796410369220571309762181628164661376953125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH4)) = q11EdgeS004G018082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 3 2 q11EdgeS004G018082E2LogH4 q11EdgeS004G018082E2LogH3 q11EdgeS004G018082E2LogH4_exact hBridge32
theorem q11EdgeS004G018082E2LogH2_exact : hsum (q11EdgeS004G018082E2LogY ^ 2) 2 4 = q11EdgeS004G018082E2LogH2 := by
  have hBridge1 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt2 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge6 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge8 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E2LogH2 = N3.frac (24348583198783937993545591234272295020264601417452774521791411267663431940832) (121313655334988508315529216252790562598900466438422965306776564472198486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E2LogH3 = N3.frac (3109972688270614221785264463128715766559533355813183) (21686237217796410369220571309762181628164661376953125) := rfl
  have hInt19 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21686237217796410369220571309762181628164661376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27605429497831624886329 : Int) * (3109972688270614221785264463128715766559533355813183 : Int) * (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) = (85852131786236330439747983714182500484508129768181460436098373223734675207 : Int) * 5594038934307824310765625 * 21686237217796410369220571309762181628164661376953125 := rfl
  have hBridge23 : ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH3) = N3.frac (85852131786236330439747983714182500484508129768181460436098373223734675207) (121313655334988508315529216252790562598900466438422965306776564472198486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121313655334988508315529216252790562598900466438422965306776564472198486328125 + (85852131786236330439747983714182500484508129768181460436098373223734675207 : Int) * 5) * (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) = (24348583198783937993545591234272295020264601417452774521791411267663431940832 : Int) * 5 * 121313655334988508315529216252790562598900466438422965306776564472198486328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH3)) = N3.frac (24348583198783937993545591234272295020264601417452774521791411267663431940832) (121313655334988508315529216252790562598900466438422965306776564472198486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24348583198783937993545591234272295020264601417452774521791411267663431940832 : Int) * 121313655334988508315529216252790562598900466438422965306776564472198486328125 = (24348583198783937993545591234272295020264601417452774521791411267663431940832 : Int) * 121313655334988508315529216252790562598900466438422965306776564472198486328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH3)) = q11EdgeS004G018082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 2 3 q11EdgeS004G018082E2LogH3 q11EdgeS004G018082E2LogH2 q11EdgeS004G018082E2LogH3_exact hBridge32
theorem q11EdgeS004G018082E2LogH1_exact : hsum (q11EdgeS004G018082E2LogY ^ 2) 1 5 = q11EdgeS004G018082E2LogH1 := by
  have hBridge1 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt2 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge6 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge8 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E2LogH1 = N3.frac (226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103) (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E2LogH2 = N3.frac (24348583198783937993545591234272295020264601417452774521791411267663431940832) (121313655334988508315529216252790562598900466438422965306776564472198486328125) := rfl
  have hInt19 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121313655334988508315529216252790562598900466438422965306776564472198486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27605429497831624886329 : Int) * (24348583198783937993545591234272295020264601417452774521791411267663431940832 : Int) * (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) = (672153096866117624151803351517798386928179436869560334293642349778024716096614742902728439853685728 : Int) * 5594038934307824310765625 * 121313655334988508315529216252790562598900466438422965306776564472198486328125 := rfl
  have hBridge23 : ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH2) = N3.frac (672153096866117624151803351517798386928179436869560334293642349778024716096614742902728439853685728) (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 + (672153096866117624151803351517798386928179436869560334293642349778024716096614742902728439853685728 : Int) * 3) * (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) = (226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103 : Int) * 3 * 678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH2)) = N3.frac (226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103) (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103 : Int) * 678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 = (226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103 : Int) * 678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH2)) = q11EdgeS004G018082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 1 4 q11EdgeS004G018082E2LogH2 q11EdgeS004G018082E2LogH1 q11EdgeS004G018082E2LogH2_exact hBridge32
theorem q11EdgeS004G018082E2LogH0_exact : hsum (q11EdgeS004G018082E2LogY ^ 2) 0 6 = q11EdgeS004G018082E2LogH0 := by
  have hBridge1 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt2 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge6 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge8 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082E2LogH0 = N3.frac (3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012) (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082E2LogH1 = N3.frac (226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103) (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125) := rfl
  have hInt19 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27605429497831624886329 : Int) * (226883256832574724390686675461059002814577023285989393272863053048734528113171204619494887711093920103 : Int) * (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) = (6263209750730066849824650570613387581421488687079142171938253209511856334669749875053440292349938351838852578488900382971887 : Int) * 5594038934307824310765625 * 678633311207125820299604616328623613282946531547359498815708232096869510191223769629776477813720703125 := rfl
  have hBridge23 : ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH1) = N3.frac (6263209750730066849824650570613387581421488687079142171938253209511856334669749875053440292349938351838852578488900382971887) (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 + (6263209750730066849824650570613387581421488687079142171938253209511856334669749875053440292349938351838852578488900382971887 : Int) * 1) * (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) = (3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012 : Int) * 1 * 3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH1)) = N3.frac (3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012) (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012 : Int) * 3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 = (3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012 : Int) * 3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082E2LogY ^ 2) * q11EdgeS004G018082E2LogH1)) = q11EdgeS004G018082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 0 5 q11EdgeS004G018082E2LogH1 q11EdgeS004G018082E2LogH0 q11EdgeS004G018082E2LogH1_exact hBridge32
theorem q11EdgeS004G018082E2LogP0_exact : (q11EdgeS004G018082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082E2LogP0 := by
  have hBridge1 : q11EdgeS004G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082E2LogP1_exact : (q11EdgeS004G018082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082E2LogP1 := by
  have hBridge1 : q11EdgeS004G018082E2LogP1 = N3.frac (27605429497831624886329) (5594038934307824310765625) := rfl
  have hBridge2 : q11EdgeS004G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt4 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge8 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge10 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27605429497831624886329 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 1 * 5594038934307824310765625 := rfl
  have hBridge15 : (q11EdgeS004G018082E2LogP0 * (q11EdgeS004G018082E2LogY ^ 2)) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27605429497831624886329 : Int) * 5594038934307824310765625 = (27605429497831624886329 : Int) * 5594038934307824310765625 := rfl
  have hBridge19 : (q11EdgeS004G018082E2LogP0 * (q11EdgeS004G018082E2LogY ^ 2)) = q11EdgeS004G018082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 0 q11EdgeS004G018082E2LogP0 q11EdgeS004G018082E2LogP1 q11EdgeS004G018082E2LogP0_exact hBridge19
theorem q11EdgeS004G018082E2LogP2_exact : (q11EdgeS004G018082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082E2LogP2 := by
  have hBridge1 : q11EdgeS004G018082E2LogP2 = N3.frac (762059737759752397344703297244587722171096241) (31293271598551818714603999003985832075273681640625) := rfl
  have hBridge2 : q11EdgeS004G018082E2LogP1 = N3.frac (27605429497831624886329) (5594038934307824310765625) := rfl
  have hBridge3 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt4 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge8 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge10 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge9.trans hBridge8
  have hInt11 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31293271598551818714603999003985832075273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27605429497831624886329 : Int) * (27605429497831624886329 : Int) * (31293271598551818714603999003985832075273681640625 : Int) = (762059737759752397344703297244587722171096241 : Int) * 5594038934307824310765625 * 5594038934307824310765625 := rfl
  have hBridge15 : (q11EdgeS004G018082E2LogP1 * (q11EdgeS004G018082E2LogY ^ 2)) = N3.frac (762059737759752397344703297244587722171096241) (31293271598551818714603999003985832075273681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31293271598551818714603999003985832075273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31293271598551818714603999003985832075273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (762059737759752397344703297244587722171096241 : Int) * 31293271598551818714603999003985832075273681640625 = (762059737759752397344703297244587722171096241 : Int) * 31293271598551818714603999003985832075273681640625 := rfl
  have hBridge19 : (q11EdgeS004G018082E2LogP1 * (q11EdgeS004G018082E2LogY ^ 2)) = q11EdgeS004G018082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 1 q11EdgeS004G018082E2LogP1 q11EdgeS004G018082E2LogP2 q11EdgeS004G018082E2LogP1_exact hBridge19
theorem q11EdgeS004G018082E2LogP3_exact : (q11EdgeS004G018082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082E2LogP3 := by
  have hBridge1 : q11EdgeS004G018082E2LogP3 = N3.frac (21036986363862901371866298515021874850227282815488227721510944189289) (175055779704168121667430326483103264933478306548950887888566471099853515625) := rfl
  have hBridge2 : q11EdgeS004G018082E2LogP2 = N3.frac (762059737759752397344703297244587722171096241) (31293271598551818714603999003985832075273681640625) := rfl
  have hBridge3 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt4 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge8 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge10 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge9.trans hBridge8
  have hInt11 : (31293271598551818714603999003985832075273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175055779704168121667430326483103264933478306548950887888566471099853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (762059737759752397344703297244587722171096241 : Int) * (27605429497831624886329 : Int) * (175055779704168121667430326483103264933478306548950887888566471099853515625 : Int) = (21036986363862901371866298515021874850227282815488227721510944189289 : Int) * 31293271598551818714603999003985832075273681640625 * 5594038934307824310765625 := rfl
  have hBridge15 : (q11EdgeS004G018082E2LogP2 * (q11EdgeS004G018082E2LogY ^ 2)) = N3.frac (21036986363862901371866298515021874850227282815488227721510944189289) (175055779704168121667430326483103264933478306548950887888566471099853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175055779704168121667430326483103264933478306548950887888566471099853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175055779704168121667430326483103264933478306548950887888566471099853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21036986363862901371866298515021874850227282815488227721510944189289 : Int) * 175055779704168121667430326483103264933478306548950887888566471099853515625 = (21036986363862901371866298515021874850227282815488227721510944189289 : Int) * 175055779704168121667430326483103264933478306548950887888566471099853515625 := rfl
  have hBridge19 : (q11EdgeS004G018082E2LogP2 * (q11EdgeS004G018082E2LogY ^ 2)) = q11EdgeS004G018082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 2 q11EdgeS004G018082E2LogP2 q11EdgeS004G018082E2LogP3 q11EdgeS004G018082E2LogP2_exact hBridge19
theorem q11EdgeS004G018082E2LogP4_exact : (q11EdgeS004G018082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082E2LogP4 := by
  have hBridge1 : q11EdgeS004G018082E2LogP4 = N3.frac (580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081) (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625) := rfl
  have hBridge2 : q11EdgeS004G018082E2LogP3 = N3.frac (21036986363862901371866298515021874850227282815488227721510944189289) (175055779704168121667430326483103264933478306548950887888566471099853515625) := rfl
  have hBridge3 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt4 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge8 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge10 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge9.trans hBridge8
  have hInt11 : (175055779704168121667430326483103264933478306548950887888566471099853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21036986363862901371866298515021874850227282815488227721510944189289 : Int) * (27605429497831624886329 : Int) * (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 : Int) = (580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081 : Int) * 175055779704168121667430326483103264933478306548950887888566471099853515625 * 5594038934307824310765625 := rfl
  have hBridge15 : (q11EdgeS004G018082E2LogP3 * (q11EdgeS004G018082E2LogY ^ 2)) = N3.frac (580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081) (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081 : Int) * 979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 = (580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081 : Int) * 979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 := rfl
  have hBridge19 : (q11EdgeS004G018082E2LogP3 * (q11EdgeS004G018082E2LogY ^ 2)) = q11EdgeS004G018082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 3 q11EdgeS004G018082E2LogP3 q11EdgeS004G018082E2LogP4 q11EdgeS004G018082E2LogP3_exact hBridge19
theorem q11EdgeS004G018082E2LogP5_exact : (q11EdgeS004G018082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082E2LogP5 := by
  have hBridge1 : q11EdgeS004G018082E2LogP5 = N3.frac (16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649) (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625) := rfl
  have hBridge2 : q11EdgeS004G018082E2LogP4 = N3.frac (580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081) (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625) := rfl
  have hBridge3 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt4 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge8 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge10 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge9.trans hBridge8
  have hInt11 : (979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (580735043914462593788471891353510610251847738360108657970896252590858517687179927684330081 : Int) * (27605429497831624886329 : Int) * (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 : Int) = (16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649 : Int) * 979268847340729899422228883591087465054756899779739536530603509519292222498158397734165191650390625 * 5594038934307824310765625 := rfl
  have hBridge15 : (q11EdgeS004G018082E2LogP4 * (q11EdgeS004G018082E2LogY ^ 2)) = N3.frac (16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649) (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649 : Int) * 5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 = (16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649 : Int) * 5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 := rfl
  have hBridge19 : (q11EdgeS004G018082E2LogP4 * (q11EdgeS004G018082E2LogY ^ 2)) = q11EdgeS004G018082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 4 q11EdgeS004G018082E2LogP4 q11EdgeS004G018082E2LogP5 q11EdgeS004G018082E2LogP4_exact hBridge19
theorem q11EdgeS004G018082E2LogP6_exact : (q11EdgeS004G018082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082E2LogP6 := by
  have hBridge1 : q11EdgeS004G018082E2LogP6 = N3.frac (442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521) (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625) := rfl
  have hBridge2 : q11EdgeS004G018082E2LogP5 = N3.frac (16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649) (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625) := rfl
  have hBridge3 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hInt4 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge8 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge10 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge9.trans hBridge8
  have hInt11 : (5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16031440311700849746354042705884041492866303054484670252350804674351583732566497780959454966062850700806140362649 : Int) * (27605429497831624886329 : Int) * (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 : Int) = (442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521 : Int) * 5478068059178788179332760707299160348914315349352554987056297040974076218635686692278547656983234359369613230228424072265625 * 5594038934307824310765625 := rfl
  have hBridge15 : (q11EdgeS004G018082E2LogP5 * (q11EdgeS004G018082E2LogY ^ 2)) = N3.frac (442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521) (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521 : Int) * 30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 = (442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521 : Int) * 30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 := rfl
  have hBridge19 : (q11EdgeS004G018082E2LogP5 * (q11EdgeS004G018082E2LogY ^ 2)) = q11EdgeS004G018082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2LogY ^ 2) 5 q11EdgeS004G018082E2LogP5 q11EdgeS004G018082E2LogP6 q11EdgeS004G018082E2LogP5_exact hBridge19
def q11EdgeS004G018082E2LogPositive : QI := ⟨((-607391344917 : Rat) / 1099511627776), ((-607391344915 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082E2LogPositive_exact : logPos q11EdgeS004G018082E2LogArgument q11EdgeS004G018082E2LogK = q11EdgeS004G018082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082E2LogArgument q11EdgeS004G018082E2LogK q11EdgeS004G018082E2LogDown q11EdgeS004G018082E2LogUp q11EdgeS004G018082E2LogY q11EdgeS004G018082E2LogH0 q11EdgeS004G018082E2LogP6 q11EdgeS004G018082E2LogPositive
    q11EdgeS004G018082E2LogDown_exact q11EdgeS004G018082E2LogUp_exact q11EdgeS004G018082E2LogY_exact q11EdgeS004G018082E2LogH0_exact q11EdgeS004G018082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E2LogDown = N3.frac (1265660445099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082E2LogUp = N3.frac (316415111275) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G018082E2LogY = N3.frac (166148817323) (2365172072875) := rfl
  have hBridge7 : q11EdgeS004G018082E2LogH0 = N3.frac (3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012) (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125) := rfl
  have hBridge8 : q11EdgeS004G018082E2LogP6 = N3.frac (442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521) (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1265660445099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265660445098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2365172072875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2365172072874 rfl
  have hInt15 : (0 : Int) * 2365172072875 ≤ (166148817323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166148817323 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G018082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166148817323 : Int) * (3802564374761630275127427820728931509379042025788399748201952102604546675849200627624086966581731349394980821126786782463050012 : Int) * (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 : Int) = (631791573661217820251813235533159234052797114707456684816505337607638578154895730974691372925253287719688955022483036141424236441200957876 : Int) * 2365172072875 * 3796301165010900208277603170158318121797620537101320606030013849395034819514530877749033526289381411043141968548297882080078125 := rfl
  have hBridge21 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0) = N3.frac (631791573661217820251813235533159234052797114707456684816505337607638578154895730974691372925253287719688955022483036141424236441200957876) (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (631791573661217820251813235533159234052797114707456684816505337607638578154895730974691372925253287719688955022483036141424236441200957876 : Int) * (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 : Int) = (1263583147322435640503626471066318468105594229414913369633010675215277156309791461949382745850506575439377910044966072282848472882401915752 : Int) * 1 * 8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) = N3.frac (1263583147322435640503626471066318468105594229414913369633010675215277156309791461949382745850506575439377910044966072282848472882401915752) (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (72479577100221157122054737838780680427763159903145303230333361251757642093915623429641581351329884860606833862565526629948983319187142114969901740550994873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166148817323 : Int) * (442554795273353656554875226217173403736213785003572373060643616341314974601995875039859922333718590168650761612520586125306193462325521 : Int) * (72479577100221157122054737838780680427763159903145303230333361251757642093915623429641581351329884860606833862565526629948983319187142114969901740550994873046875 : Int) = (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283 : Int) * 2365172072875 * 30644526007834239666770333034084904002256825608741832303643173572053689131489391880316589268458463875648907954538342007671031751669943332672119140625 := rfl
  have hBridge31 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) = N3.frac (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283) (72479577100221157122054737838780680427763159903145303230333361251757642093915623429641581351329884860606833862565526629948983319187142114969901740550994873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2365172072875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (166148817323 : Int) * (166148817323 : Int) * (5594038934307824310765625 : Int) = (27605429497831624886329 : Int) * 2365172072875 * 2365172072875 := rfl
  have hBridge36 : (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) = N3.frac (27605429497831624886329) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G018082E2LogY ^ 2) = (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogY) := pow_two q11EdgeS004G018082E2LogY
  have hBridge38 : (q11EdgeS004G018082E2LogY ^ 2) = N3.frac (27605429497831624886329) (5594038934307824310765625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5594038934307824310765625 - (27605429497831624886329 : Int) * 1) * (5594038934307824310765625 : Int) = (5566433504809992685879296 : Int) * 1 * 5594038934307824310765625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2)) = N3.frac (5566433504809992685879296) (5594038934307824310765625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (72479577100221157122054737838780680427763159903145303230333361251757642093915623429641581351329884860606833862565526629948983319187142114969901740550994873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5594038934307824310765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72121905321535122934479052427143844475299696685913035762052973493119526858110416143674191719424317263663853213492232866904029696000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5566433504809992685879296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283 : Int) * 5594038934307824310765625 * (72121905321535122934479052427143844475299696685913035762052973493119526858110416143674191719424317263663853213492232866904029696000000000000000000000000000000000 : Int) = (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283 : Int) * 72479577100221157122054737838780680427763159903145303230333361251757642093915623429641581351329884860606833862565526629948983319187142114969901740550994873046875 * (5566433504809992685879296 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))) = N3.frac (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283) (72121905321535122934479052427143844475299696685913035762052973493119526858110416143674191719424317263663853213492232866904029696000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72121905321535122934479052427143844475299696685913035762052973493119526858110416143674191719424317263663853213492232866904029696000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283 : Int) * (36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 : Int) = (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283 : Int) * 1 * 72121905321535122934479052427143844475299696685913035762052973493119526858110416143674191719424317263663853213492232866904029696000000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2)))) = N3.frac (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283) (36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G018082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G018082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G018082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G018082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((316415111275 : Int) * 1099511627776 - (1265660445099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G018082E2LogUp - q11EdgeS004G018082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1265660445099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1265660445099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1265660445099 : Int) = (1 : Int) * 1099511627776 * (1265660445099 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G018082E2LogUp - q11EdgeS004G018082E2LogDown) / q11EdgeS004G018082E2LogDown) = N3.frac (1) (1265660445099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1263583147322435640503626471066318468105594229414913369633010675215277156309791461949382745850506575439377910044966072282848472882401915752 : Int) * 36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 - (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283 : Int) * 8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375) * (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 : Int) = (1172275261228127472499301987044126532393708439797877576472825157151313422107313433639182515945697730546552773840686286310650309520799019121891472599128167128313059 : Int) * 8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 * 36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) = N3.frac (1172275261228127472499301987044126532393708439797877576472825157151313422107313433639182515945697730546552773840686286310650309520799019121891472599128167128313059) (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G018082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1172275261228127472499301987044126532393708439797877576472825157151313422107313433639182515945697730546552773840686286310650309520799019121891472599128167128313059 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000) * (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 : Int) = (-4601696249413828647930802087694069720310918949939176659038414248912378206114464193292649309283861623085193431504964053009555961041857943559372172486055832871686941 : Int) * 8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) + ((q11EdgeS004G018082E2LogK : Rat) * L2.hi)) = N3.frac (-4601696249413828647930802087694069720310918949939176659038414248912378206114464193292649309283861623085193431504964053009555961041857943559372172486055832871686941) (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1263583147322435640503626471066318468105594229414913369633010675215277156309791461949382745850506575439377910044966072282848472882401915752 : Int) * 36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 + (73529955835290100532510045485815444182782309844232943114062482612299239332751397273197221579333977881220259152543503773710387125012419871389800283 : Int) * 8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375) * (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) = (234455052245632288667779578214114510406944577306618004379994638554206423794856063177550849418247589532584485227693482014075756923908494664148645667421749843208761 : Int) * 8978905495706608267581707923400020614055754886978601301663959080638612568803984497308874839401727039058400505804285756312310695648193359375 * 36060952660767561467239526213571922237649848342956517881026486746559763429055208071837095859712158631831926606746116433452014848000000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) = N3.frac (234455052245632288667779578214114510406944577306618004379994638554206423794856063177550849418247589532584485227693482014075756923908494664148645667421749843208761) (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1265660445099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((234455052245632288667779578214114510406944577306618004379994638554206423794856063177550849418247589532584485227693482014075756923908494664148645667421749843208761 : Int) * 1265660445099 + (1 : Int) * 1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000) * (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) = (234455052246948610134077077552195676146936544424718324129461613064029390737003478824367366990529022874734037691520246636804265186308494664148645667421749843208761 : Int) * 1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 * 1265660445099 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) + ((q11EdgeS004G018082E2LogUp - q11EdgeS004G018082E2LogDown) / q11EdgeS004G018082E2LogDown)) = N3.frac (234455052246948610134077077552195676146936544424718324129461613064029390737003478824367366990529022874734037691520246636804265186308494664148645667421749843208761) (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G018082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((234455052246948610134077077552195676146936544424718324129461613064029390737003478824367366990529022874734037691520246636804265186308494664148645667421749843208761 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000) * (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Int) = (-920339249881442613950277721382516113054202467411625500165406845155264343781248622874307936984960497238696329548891119498446353916991227292878600263637450156791239 : Int) * 1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) + ((q11EdgeS004G018082E2LogUp - q11EdgeS004G018082E2LogDown) / q11EdgeS004G018082E2LogDown)) + ((q11EdgeS004G018082E2LogK : Rat) * L2.lo)) = N3.frac (-920339249881442613950277721382516113054202467411625500165406845155264343781248622874307936984960497238696329548891119498446353916991227292878600263637450156791239) (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-607391344917 : Int) * 8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 ≤ (-4601696249413828647930802087694069720310918949939176659038414248912378206114464193292649309283861623085193431504964053009555961041857943559372172486055832871686941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2631185146384446328402708025412278024692608443058102789305410812804578641302706006205947556045481860599332383429632546752770284974767329259310537232082958007926784 rfl
  have hInt114 : (-4601696249413828647930802087694069720310918949939176659038414248912378206114464193292649309283861623085193431504964053009555961041857943559372172486055832871686941 : Int) * 1099511627776 < ((-607391344917 : Int)+1) * 8330080064637306698932330555335114036897114967222955630517118438455305352111753064594369143593508643953175046158352896127415429888000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5698894918252860370529622529922836012204506524164852841211707625650726710809047058388421587548026783353842662728720349374645144913232670740689462767917041992073215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) + ((q11EdgeS004G018082E2LogK : Rat) * L2.hi))) = N3.frac (-607391344917) 1099511627776 := root129_rdn_cert (-607391344917 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-607391344915 : Int)-1) * 1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 < (-920339249881442613950277721382516113054202467411625500165406845155264343781248622874307936984960497238696329548891119498446353916991227292878600263637450156791239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315002042894688491296722179459143631132908496700830616888460188428990724603031581756118141620721924440666361707217913461306744776652331371564435392398386094145535 rfl
  have hInt118 : (-920339249881442613950277721382516113054202467411625500165406845155264343781248622874307936984960497238696329548891119498446353916991227292878600263637450156791239 : Int) * 1099511627776 ≤ (-607391344915 : Int) * 1666016012927461339786466111067022807379422993444591126103423687691061070422350612918873828718701728790635009231670579225483085977600000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1351013970032772848489743931607879176246514496743760509214963499262070345819319031162755687097979804349968647524452665764176341200947668628435564607601613905854464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) + ((q11EdgeS004G018082E2LogUp - q11EdgeS004G018082E2LogDown) / q11EdgeS004G018082E2LogDown)) + ((q11EdgeS004G018082E2LogK : Rat) * L2.lo))) = N3.frac (-607391344915) 1099511627776 := root129_rup_cert (-607391344915 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G018082E2LogPositive.lo = N3.frac (-607391344917) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G018082E2LogPositive.hi = N3.frac (-607391344915) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-607391344917 : Int) * 1099511627776 = (-607391344917 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) + ((q11EdgeS004G018082E2LogK : Rat) * L2.hi))) = q11EdgeS004G018082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-607391344915 : Int) * 1099511627776 = (-607391344915 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082E2LogY * q11EdgeS004G018082E2LogP6) / ((1 : Rat) - (q11EdgeS004G018082E2LogY ^ 2))))) + ((q11EdgeS004G018082E2LogUp - q11EdgeS004G018082E2LogDown) / q11EdgeS004G018082E2LogDown)) + ((q11EdgeS004G018082E2LogK : Rat) * L2.lo))) = q11EdgeS004G018082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G018082E2LogValue : QI := ⟨((-607391344917 : Rat) / 1099511627776), ((-607391344915 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082E2LogValue_exact : logI q11EdgeS004G018082E2LogArgument = q11EdgeS004G018082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082E2LogArgument q11EdgeS004G018082E2LogK q11EdgeS004G018082E2LogPositive q11EdgeS004G018082E2LogValue q11EdgeS004G018082E2LogK_exact q11EdgeS004G018082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E2LogArgument = N3.frac (1170337225266905508819835385176361907273041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (1170337225266905508819835385176361907273041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170337225266905508819835385176361907273040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082E2LogPositive.lo = N3.frac (-607391344917) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082E2LogPositive.hi = N3.frac (-607391344915) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082E2LogValue.lo = N3.frac (-607391344917) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082E2LogValue.hi = N3.frac (-607391344915) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-607391344917 : Int) * 1099511627776 = (-607391344917 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082E2LogPositive.lo = q11EdgeS004G018082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-607391344915 : Int) * 1099511627776 = (-607391344915 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082E2LogPositive.hi = q11EdgeS004G018082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082E2AtanMagnitude : Rat := ((129619224113714145929 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082E2AtanReduced : Rat := ((129619224113714145929 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082E2AtanRatio : Rat := ((129619224113714145929 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082E2AtanDown : Rat := ((66347361509 : Rat) / 549755813888)
def q11EdgeS004G018082E2AtanUp : Rat := ((132694723019 : Rat) / 1099511627776)
def q11EdgeS004G018082E2AtanIndex : Nat := 0
theorem q11EdgeS004G018082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082E2AtanArgument = q11EdgeS004G018082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082E2AtanArgument = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (129619224113714145929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129619224113714145929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082E2AtanMagnitude = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129619224113714145929 : Int) * 1074027970775000000000 = (129619224113714145929 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082E2AtanArgument = q11EdgeS004G018082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082E2AtanMagnitude = q11EdgeS004G018082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G018082E2AtanMagnitude = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (129619224113714145929 : Int) * 1 ≤ (1 : Int) * 1074027970775000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944408746661285854071 rfl
  have hBridge6 : q11EdgeS004G018082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082E2AtanReduced = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129619224113714145929 : Int) * 1074027970775000000000 = (129619224113714145929 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082E2AtanMagnitude = q11EdgeS004G018082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082E2AtanIndex_exact : atIdx q11EdgeS004G018082E2AtanReduced = q11EdgeS004G018082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G018082E2AtanReduced = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (129619224113714145929 : Int) * 8 < (1 : Int) * 1074027970775000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37074177865286832567 rfl
  have hBridge13 : q11EdgeS004G018082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G018082E2AtanIndex]
theorem q11EdgeS004G018082E2AtanRatio_exact : (q11EdgeS004G018082E2AtanReduced - (q11EdgeS004G018082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082E2AtanReduced * ((q11EdgeS004G018082E2AtanIndex : Rat) / 4)) = q11EdgeS004G018082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G018082E2AtanReduced = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G018082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G018082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G018082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((129619224113714145929 : Int) * 1 - (0 : Int) * 1074027970775000000000) * (1074027970775000000000 : Int) = (129619224113714145929 : Int) * 1074027970775000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G018082E2AtanReduced - ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (129619224113714145929) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129619224113714145929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1074027970775000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G018082E2AtanReduced * ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082E2AtanReduced * ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (129619224113714145929 : Int) * 1 * (1074027970775000000000 : Int) = (129619224113714145929 : Int) * 1074027970775000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082E2AtanReduced - ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082E2AtanReduced * ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (129619224113714145929) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082E2AtanRatio = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt35 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (129619224113714145929 : Int) * 1074027970775000000000 = (129619224113714145929 : Int) * 1074027970775000000000 := rfl
  have hBridge38 : ((q11EdgeS004G018082E2AtanReduced - ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082E2AtanReduced * ((q11EdgeS004G018082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082E2AtanDown_exact : rdn q11EdgeS004G018082E2AtanRatio = q11EdgeS004G018082E2AtanDown := by
  have hBridge1 : q11EdgeS004G018082E2AtanRatio = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt2 : 0 < (1074027970775000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132694723018 : Int) * 1074027970775000000000 ≤ (129619224113714145929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 758767716602393723904 rfl
  have hInt4 : (129619224113714145929 : Int) * 1099511627776 < ((132694723018 : Int)+1) * 1074027970775000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315260254172606276095 rfl
  have hBridge5 : (rdn q11EdgeS004G018082E2AtanRatio) = N3.frac (132694723018) 1099511627776 := root129_rdn_cert (132694723018 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132694723018 : Int) * 549755813888 = (66347361509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082E2AtanRatio) = q11EdgeS004G018082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082E2AtanUp_exact : rup q11EdgeS004G018082E2AtanRatio = q11EdgeS004G018082E2AtanUp := by
  have hBridge1 : q11EdgeS004G018082E2AtanRatio = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt2 : 0 < (1074027970775000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132694723019 : Int)-1) * 1074027970775000000000 < (129619224113714145929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 758767716602393723903 rfl
  have hInt4 : (129619224113714145929 : Int) * 1099511627776 ≤ (132694723019 : Int) * 1074027970775000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315260254172606276096 rfl
  have hBridge5 : (rup q11EdgeS004G018082E2AtanRatio) = N3.frac (132694723019) 1099511627776 := root129_rup_cert (132694723019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082E2AtanUp = N3.frac (132694723019) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132694723019 : Int) * 1099511627776 = (132694723019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082E2AtanRatio) = q11EdgeS004G018082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082E2AtanH0 : Rat := ((790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447 : Rat) / (315 * 2 ^ 390))
def q11EdgeS004G018082E2AtanH1 : Rat := ((868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273 : Rat) / (315 * 2 ^ 312))
def q11EdgeS004G018082E2AtanH2 : Rat := ((1721348422253574268113282729921249513198166385046493112701996666688571047 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G018082E2AtanH3 : Rat := ((812892748812533699293239930604321608217924922189 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G018082E2AtanH4 : Rat := ((298629841138852437966205 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G018082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082E2AtanP1 : Rat := ((4401972379205934757081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G018082E2AtanP2 : Rat := ((19377360827291957866135682455572010479640561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G018082E2AtanP3 : Rat := ((85298607143646259990400308173970423659550666923092184225729562441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G018082E2AtanP4 : Rat := ((375482112631068869765869405558622988568024273230088933870859565656933134650287756394721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G018082E2AtanP5 : Rat := ((1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G018082E2AtanP6 : Rat := ((7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G018082E2AtanH6_exact : hsum (-q11EdgeS004G018082E2AtanDown ^ 2) 6 0 = q11EdgeS004G018082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge8 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (-4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082E2AtanH5_exact : hsum (-q11EdgeS004G018082E2AtanDown ^ 2) 5 1 = q11EdgeS004G018082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge8 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (-4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4401972379205934757081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH6)) = q11EdgeS004G018082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E2AtanDown ^ 2) 5 0 q11EdgeS004G018082E2AtanH6 q11EdgeS004G018082E2AtanH5 q11EdgeS004G018082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d91b1cac122a567b : q11EdgeS004G018082E2AtanH4 = N3.frac (298629841138852437966205) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanH4_exact : hsum (-q11EdgeS004G018082E2AtanDown ^ 2) 4 2 = q11EdgeS004G018082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge8 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (-4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E2AtanH4 = N3.frac (298629841138852437966205) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d91b1cac122a567b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4401972379205934757081 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-400179307200539523371 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH5) = N3.frac (-400179307200539523371) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-400179307200539523371 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (298629841138852437966205 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH5)) = N3.frac (298629841138852437966205) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (298629841138852437966205 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (298629841138852437966205 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH5)) = q11EdgeS004G018082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E2AtanDown ^ 2) 4 1 q11EdgeS004G018082E2AtanH5 q11EdgeS004G018082E2AtanH4 q11EdgeS004G018082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f677236bae4a8523 : q11EdgeS004G018082E2AtanH3 = N3.frac (812892748812533699293239930604321608217924922189) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanH3_exact : hsum (-q11EdgeS004G018082E2AtanDown ^ 2) 3 3 = q11EdgeS004G018082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge8 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (-4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E2AtanH3 = N3.frac (812892748812533699293239930604321608217924922189) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f677236bae4a8523
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E2AtanH4 = N3.frac (298629841138852437966205) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d91b1cac122a567b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4401972379205934757081 : Int) * (298629841138852437966205 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1314560312299884599476112542655370048362447605 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH4) = N3.frac (-1314560312299884599476112542655370048362447605) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1314560312299884599476112542655370048362447605 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (812892748812533699293239930604321608217924922189 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH4)) = N3.frac (812892748812533699293239930604321608217924922189) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (812892748812533699293239930604321608217924922189 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (812892748812533699293239930604321608217924922189 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH4)) = q11EdgeS004G018082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E2AtanDown ^ 2) 3 2 q11EdgeS004G018082E2AtanH4 q11EdgeS004G018082E2AtanH3 q11EdgeS004G018082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de428b6697f7ffb9 : q11EdgeS004G018082E2AtanH2 = N3.frac (1721348422253574268113282729921249513198166385046493112701996666688571047) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanH2_exact : hsum (-q11EdgeS004G018082E2AtanDown ^ 2) 2 4 = q11EdgeS004G018082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge8 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (-4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E2AtanH2 = N3.frac (1721348422253574268113282729921249513198166385046493112701996666688571047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_de428b6697f7ffb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E2AtanH3 = N3.frac (812892748812533699293239930604321608217924922189) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f677236bae4a8523
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4401972379205934757081 : Int) * (812892748812533699293239930604321608217924922189 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-3578331427529561264055149474512180163902615188088859839791887541770309 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH3) = N3.frac (-3578331427529561264055149474512180163902615188088859839791887541770309) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-3578331427529561264055149474512180163902615188088859839791887541770309 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1721348422253574268113282729921249513198166385046493112701996666688571047 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH3)) = N3.frac (1721348422253574268113282729921249513198166385046493112701996666688571047) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1721348422253574268113282729921249513198166385046493112701996666688571047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1721348422253574268113282729921249513198166385046493112701996666688571047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH3)) = q11EdgeS004G018082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E2AtanDown ^ 2) 2 3 q11EdgeS004G018082E2AtanH3 q11EdgeS004G018082E2AtanH2 q11EdgeS004G018082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0172245da0e4cdcb : q11EdgeS004G018082E2AtanH1 = N3.frac (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanH1_exact : hsum (-q11EdgeS004G018082E2AtanDown ^ 2) 1 5 = q11EdgeS004G018082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge8 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (-4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E2AtanH1 = N3.frac (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0172245da0e4cdcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E2AtanH2 = N3.frac (1721348422253574268113282729921249513198166385046493112701996666688571047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_de428b6697f7ffb9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4401972379205934757081 : Int) * (1721348422253574268113282729921249513198166385046493112701996666688571047 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-7577328209749948331448363451618958445441329429181395210847092854968384382971293416242954833807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH2) = N3.frac (-7577328209749948331448363451618958445441329429181395210847092854968384382971293416242954833807) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-7577328209749948331448363451618958445441329429181395210847092854968384382971293416242954833807 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH2)) = N3.frac (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH2)) = q11EdgeS004G018082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E2AtanDown ^ 2) 1 4 q11EdgeS004G018082E2AtanH2 q11EdgeS004G018082E2AtanH1 q11EdgeS004G018082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a512f45c41b10c0b : q11EdgeS004G018082E2AtanH0 = N3.frac (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanH0_exact : hsum (-q11EdgeS004G018082E2AtanDown ^ 2) 0 6 = q11EdgeS004G018082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge8 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (-4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082E2AtanH0 = N3.frac (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a512f45c41b10c0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082E2AtanH1 = N3.frac (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0172245da0e4cdcb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4401972379205934757081 : Int) * (868511104492185827650884758219486401059574197318664467462744191603363925019244557179112588636273 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-3823161893008241457980198456874268242589017300180643200273858871634978174935224053949816597040874989051426961320199113 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH1) = N3.frac (-3823161893008241457980198456874268242589017300180643200273858871634978174935224053949816597040874989051426961320199113) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-3823161893008241457980198456874268242589017300180643200273858871634978174935224053949816597040874989051426961320199113 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH1)) = N3.frac (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082E2AtanDown ^ 2)) * q11EdgeS004G018082E2AtanH1)) = q11EdgeS004G018082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082E2AtanDown ^ 2) 0 5 q11EdgeS004G018082E2AtanH1 q11EdgeS004G018082E2AtanH0 q11EdgeS004G018082E2AtanH1_exact hBridge33
theorem q11EdgeS004G018082E2AtanP0_exact : (q11EdgeS004G018082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1b5fc4c39dc6265 : q11EdgeS004G018082E2AtanP1 = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanP1_exact : (q11EdgeS004G018082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G018082E2AtanP1 = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b1b5fc4c39dc6265
  have hBridge2 : q11EdgeS004G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge10 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4401972379205934757081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E2AtanP0 * (q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4401972379205934757081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4401972379205934757081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E2AtanP0 * (q11EdgeS004G018082E2AtanDown ^ 2)) = q11EdgeS004G018082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2AtanDown ^ 2) 0 q11EdgeS004G018082E2AtanP0 q11EdgeS004G018082E2AtanP1 q11EdgeS004G018082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_865f713af6299970 : q11EdgeS004G018082E2AtanP2 = N3.frac (19377360827291957866135682455572010479640561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanP2_exact : (q11EdgeS004G018082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G018082E2AtanP2 = N3.frac (19377360827291957866135682455572010479640561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_865f713af6299970
  have hBridge2 : q11EdgeS004G018082E2AtanP1 = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b1b5fc4c39dc6265
  have hBridge3 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge10 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4401972379205934757081 : Int) * (4401972379205934757081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19377360827291957866135682455572010479640561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E2AtanP1 * (q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (19377360827291957866135682455572010479640561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19377360827291957866135682455572010479640561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19377360827291957866135682455572010479640561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E2AtanP1 * (q11EdgeS004G018082E2AtanDown ^ 2)) = q11EdgeS004G018082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2AtanDown ^ 2) 1 q11EdgeS004G018082E2AtanP1 q11EdgeS004G018082E2AtanP2 q11EdgeS004G018082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f18acdb038be1fa7 : q11EdgeS004G018082E2AtanP3 = N3.frac (85298607143646259990400308173970423659550666923092184225729562441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanP3_exact : (q11EdgeS004G018082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G018082E2AtanP3 = N3.frac (85298607143646259990400308173970423659550666923092184225729562441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f18acdb038be1fa7
  have hBridge2 : q11EdgeS004G018082E2AtanP2 = N3.frac (19377360827291957866135682455572010479640561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_865f713af6299970
  have hBridge3 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge10 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19377360827291957866135682455572010479640561 : Int) * (4401972379205934757081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (85298607143646259990400308173970423659550666923092184225729562441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E2AtanP2 * (q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (85298607143646259990400308173970423659550666923092184225729562441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85298607143646259990400308173970423659550666923092184225729562441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (85298607143646259990400308173970423659550666923092184225729562441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E2AtanP2 * (q11EdgeS004G018082E2AtanDown ^ 2)) = q11EdgeS004G018082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2AtanDown ^ 2) 2 q11EdgeS004G018082E2AtanP2 q11EdgeS004G018082E2AtanP3 q11EdgeS004G018082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e6df168ba06c41e : q11EdgeS004G018082E2AtanP4 = N3.frac (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanP4_exact : (q11EdgeS004G018082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G018082E2AtanP4 = N3.frac (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e6df168ba06c41e
  have hBridge2 : q11EdgeS004G018082E2AtanP3 = N3.frac (85298607143646259990400308173970423659550666923092184225729562441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f18acdb038be1fa7
  have hBridge3 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge10 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85298607143646259990400308173970423659550666923092184225729562441 : Int) * (4401972379205934757081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E2AtanP3 * (q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E2AtanP3 * (q11EdgeS004G018082E2AtanDown ^ 2)) = q11EdgeS004G018082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2AtanDown ^ 2) 3 q11EdgeS004G018082E2AtanP3 q11EdgeS004G018082E2AtanP4 q11EdgeS004G018082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_538d8fdc45177a90 : q11EdgeS004G018082E2AtanP5 = N3.frac (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanP5_exact : (q11EdgeS004G018082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G018082E2AtanP5 = N3.frac (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_538d8fdc45177a90
  have hBridge2 : q11EdgeS004G018082E2AtanP4 = N3.frac (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e6df168ba06c41e
  have hBridge3 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge10 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (375482112631068869765869405558622988568024273230088933870859565656933134650287756394721 : Int) * (4401972379205934757081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E2AtanP4 * (q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E2AtanP4 * (q11EdgeS004G018082E2AtanDown ^ 2)) = q11EdgeS004G018082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2AtanDown ^ 2) 4 q11EdgeS004G018082E2AtanP4 q11EdgeS004G018082E2AtanP5 q11EdgeS004G018082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44d17183f79d23ae : q11EdgeS004G018082E2AtanP6 = N3.frac (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanP6_exact : (q11EdgeS004G018082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G018082E2AtanP6 = N3.frac (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44d17183f79d23ae
  have hBridge2 : q11EdgeS004G018082E2AtanP5 = N3.frac (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_538d8fdc45177a90
  have hBridge3 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66347361509 : Int) * (66347361509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4401972379205934757081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082E2AtanDown ^ 2) = (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanDown) := pow_two q11EdgeS004G018082E2AtanDown
  have hBridge10 : (q11EdgeS004G018082E2AtanDown ^ 2) = N3.frac (4401972379205934757081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1652861888687856999609045169658823002329360509616018917364831296826478386258680223319109336411154373485769401 : Int) * (4401972379205934757081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082E2AtanP5 * (q11EdgeS004G018082E2AtanDown ^ 2)) = N3.frac (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082E2AtanP5 * (q11EdgeS004G018082E2AtanDown ^ 2)) = q11EdgeS004G018082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082E2AtanDown ^ 2) 5 q11EdgeS004G018082E2AtanP5 q11EdgeS004G018082E2AtanP6 q11EdgeS004G018082E2AtanP5_exact hBridge19
def q11EdgeS004G018082E2AtanSeries : QI := ⟨((15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Rat) / (315 * 2 ^ 507)), ((15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Rat) / (315 * 2 ^ 507))⟩
def q11EdgeS004G018082E2AtanShifted : QI := ⟨((15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Rat) / (315 * 2 ^ 507)), ((15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Rat) / (315 * 2 ^ 507))⟩
def q11EdgeS004G018082E2AtanPositive : QI := ⟨((15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Rat) / (315 * 2 ^ 507)), ((15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Rat) / (315 * 2 ^ 507))⟩
def q11EdgeS004G018082E2AtanValue : QI := ⟨((132056066309 : Rat) / 1099511627776), ((132056066311 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bfe727cf84299584 : q11EdgeS004G018082E2AtanSeries.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f12680ea2b98629f : q11EdgeS004G018082E2AtanSeries.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanSeries_exact : atser q11EdgeS004G018082E2AtanRatio = q11EdgeS004G018082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082E2AtanRatio q11EdgeS004G018082E2AtanDown q11EdgeS004G018082E2AtanUp q11EdgeS004G018082E2AtanH0 q11EdgeS004G018082E2AtanP6 q11EdgeS004G018082E2AtanSeries
    q11EdgeS004G018082E2AtanDown_exact q11EdgeS004G018082E2AtanUp_exact q11EdgeS004G018082E2AtanH0_exact q11EdgeS004G018082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E2AtanDown = N3.frac (66347361509) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082E2AtanUp = N3.frac (132694723019) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082E2AtanH0 = N3.frac (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a512f45c41b10c0b
  have hBridge7 : q11EdgeS004G018082E2AtanP6 = N3.frac (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44d17183f79d23ae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (66347361509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66347361509 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (66347361509 : Int) * (790521283026304459461565249962020986067818526392402761625563736157958772738448541872161791101439024329610193323265211447 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (52449001345504727528195305130222154882886208161564403616701229698792785422395819311386242017544114237316893869470055084157433993523 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanH0) = N3.frac (52449001345504727528195305130222154882886208161564403616701229698792785422395819311386242017544114237316893869470055084157433993523) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66347361509 : Int) * (7275852380646100776516207328450461938887743770696151123883320054958735357915710524727149201979800152328517037007957647805317878481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (482733608184845123210766425218297899057430201323740339211183279621496962869094150934668251690734659222113387984232497768700725736239838787829 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanP6) = N3.frac (482733608184845123210766425218297899057430201323740339211183279621496962869094150934668251690734659222113387984232497768700725736239838787829) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (482733608184845123210766425218297899057430201323740339211183279621496962869094150934668251690734659222113387984232497768700725736239838787829 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (37133354475757317170058955786022915312110015486441564554706406124730535605314934687282173206979589170931799075710192136053901979710756829833 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanP6) / (13 : Rat)) = N3.frac (37133354475757317170058955786022915312110015486441564554706406124730535605314934687282173206979589170931799075710192136053901979710756829833) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : ((52449001345504727528195305130222154882886208161564403616701229698792785422395819311386242017544114237316893869470055084157433993523 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (37133354475757317170058955786022915312110015486441564554706406124730535605314934687282173206979589170931799075710192136053901979710756829833 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanH0) - ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanP6) / (13 : Rat))) = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt37 : ((52449001345504727528195305130222154882886208161564403616701229698792785422395819311386242017544114237316893869470055084157433993523 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (37133354475757317170058955786022915312110015486441564554706406124730535605314934687282173206979589170931799075710192136053901979710756829833 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (15851737984907469783296373583513970774461425111656291721997862860173928800689793340789350759238517758865850962816373594078768319231682786834989625354421907 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanH0) + ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanP6) / (13 : Rat))) = N3.frac (15851737984907469783296373583513970774461425111656291721997862860173928800689793340789350759238517758865850962816373594078768319231682786834989625354421907) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((132694723019 : Int) * 549755813888 - (66347361509 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G018082E2AtanUp - q11EdgeS004G018082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt47 : ((15851737984907469783296373583513970774461425111656291721997862860173928800689793340789350759238517758865850962816373594078768319231682786834989625354421907 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 507 : Nat) : Int)) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * ((315 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanH0) + ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G018082E2AtanUp - q11EdgeS004G018082E2AtanDown)) = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082E2AtanSeries.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfe727cf84299584
  have hBridge52 : q11EdgeS004G018082E2AtanSeries.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f12680ea2b98629f
  have hInt53 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt54 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanH0) - ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanP6) / (13 : Rat))) = q11EdgeS004G018082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt58 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanH0) + ((q11EdgeS004G018082E2AtanDown * q11EdgeS004G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G018082E2AtanUp - q11EdgeS004G018082E2AtanDown)) = q11EdgeS004G018082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b794ee9f50c3518e : q11EdgeS004G018082E2AtanShifted.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ee4318972353690 : q11EdgeS004G018082E2AtanShifted.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanShifted_exact : atanS q11EdgeS004G018082E2AtanReduced = q11EdgeS004G018082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082E2AtanReduced q11EdgeS004G018082E2AtanRatio q11EdgeS004G018082E2AtanIndex q11EdgeS004G018082E2AtanSeries q11EdgeS004G018082E2AtanShifted
    q11EdgeS004G018082E2AtanIndex_exact q11EdgeS004G018082E2AtanRatio_exact q11EdgeS004G018082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E2AtanSeries.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfe727cf84299584
  have hBridge5 : q11EdgeS004G018082E2AtanSeries.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f12680ea2b98629f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt8 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt9 : ((0 : Int) * ((315 * 2 ^ 507 : Nat) : Int) + (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * 1) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * 1 * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G018082E2AtanSeries.lo) = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt13 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : ((0 : Int) * ((315 * 2 ^ 507 : Nat) : Int) + (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * 1) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * 1 * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G018082E2AtanSeries.hi) = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G018082E2AtanShifted.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b794ee9f50c3518e
  have hBridge17 : q11EdgeS004G018082E2AtanShifted.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ee4318972353690
  have hInt18 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt20 : (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G018082E2AtanSeries.lo) = q11EdgeS004G018082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt24 : (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G018082E2AtanSeries.hi) = q11EdgeS004G018082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G018082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_63ed426b01fe8f0a : q11EdgeS004G018082E2AtanPositive.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f7efd7cbd480ddb : q11EdgeS004G018082E2AtanPositive.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082E2AtanPositive_exact : atanP q11EdgeS004G018082E2AtanMagnitude = q11EdgeS004G018082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082E2AtanMagnitude q11EdgeS004G018082E2AtanReduced q11EdgeS004G018082E2AtanShifted q11EdgeS004G018082E2AtanPositive
    q11EdgeS004G018082E2AtanReduced_exact q11EdgeS004G018082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E2AtanMagnitude = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (129619224113714145929 : Int) * 1 ≤ (1 : Int) * 1074027970775000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944408746661285854071 rfl
  have hBridge8 : q11EdgeS004G018082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082E2AtanShifted.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b794ee9f50c3518e
  have hBridge10 : q11EdgeS004G018082E2AtanShifted.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ee4318972353690
  have hBridge11 : q11EdgeS004G018082E2AtanPositive.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63ed426b01fe8f0a
  have hBridge12 : q11EdgeS004G018082E2AtanPositive.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f7efd7cbd480ddb
  have hInt13 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G018082E2AtanShifted.lo = q11EdgeS004G018082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt18 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G018082E2AtanShifted.hi = q11EdgeS004G018082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G018082E2AtanValue_exact : atanI q11EdgeS004G018082E2AtanArgument = q11EdgeS004G018082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082E2AtanArgument q11EdgeS004G018082E2AtanMagnitude q11EdgeS004G018082E2AtanPositive q11EdgeS004G018082E2AtanValue
    q11EdgeS004G018082E2AtanMagnitude_exact q11EdgeS004G018082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E2AtanArgument = N3.frac (129619224113714145929) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (129619224113714145929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129619224113714145929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082E2AtanPositive.lo = N3.frac (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63ed426b01fe8f0a
  have hBridge10 : q11EdgeS004G018082E2AtanPositive.hi = N3.frac (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f7efd7cbd480ddb
  have hInt11 : 0 < ((315 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt12 : (132056066309 : Int) * ((315 * 2 ^ 507 : Nat) : Int) ≤ (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80002008112067049506818758961713030804375640657175203973405013120055513655177037248759155124807780721289662607647665049581359792368986385747888835146022912 rfl
  have hInt13 : (15851737984884075769976646473696833632316230675009662412241404674504463764831213103358002350385529989745453821638686560661070898185968828587771848551627117 : Int) * 1099511627776 < ((132056066309 : Int)+1) * ((315 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51981101198305390692113049614375767012999366639281168338561294841580601015859440804134294997772674895034088496375557013510279991561112662162317397257617407 rfl
  have hBridge14 : (rdn q11EdgeS004G018082E2AtanPositive.lo) = N3.frac (132056066309) 1099511627776 := root129_rdn_cert (132056066309 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((315 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt16 : ((132056066311 : Int)-1) * ((315 * 2 ^ 507 : Nat) : Int) < (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105723997777453629553975127822004458377730339931169861827318150996041280249623491317295306231394509141145210371428664989391554132851503981352641334138109951 rfl
  have hInt17 : (15851737985027507721937674554325152796847270739868060327337153132698420309757419329281565867922343005748785529578500728271058735029054138438868508395374227 : Int) * 1099511627776 ≤ (132056066311 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26259111532918810644956680754084339439644667365286510484648156965594834421412986735598143891185946475178540732594557073700085651078595066557564898265530368 rfl
  have hBridge18 : (rup q11EdgeS004G018082E2AtanPositive.hi) = N3.frac (132056066311) 1099511627776 := root129_rup_cert (132056066311 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082E2AtanValue.lo = N3.frac (132056066309) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082E2AtanValue.hi = N3.frac (132056066311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (132056066309 : Int) * 1099511627776 = (132056066309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082E2AtanPositive.lo) = q11EdgeS004G018082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (132056066311 : Int) * 1099511627776 = (132056066311 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082E2AtanPositive.hi) = q11EdgeS004G018082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082E2 : EV := ⟨⟨((-28086566273 : Rat) / 1099511627776), ((-28086566271 : Rat) / 1099511627776)⟩, ⟨((-607391344917 : Rat) / 2199023255552), ((-607391344915 : Rat) / 2199023255552)⟩, ⟨((132056066309 : Rat) / 1099511627776), ((132056066311 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082E2AtU_exact : edge q11EdgeS004G018082E2U q11EdgeS004G018082Y = q11EdgeS004G018082E2 := by
  refine q11Edge082_exact q11EdgeS004G018082E2U q11EdgeS004G018082Y q11EdgeS004G018082E2LogArgument q11EdgeS004G018082E2AtanArgument q11EdgeS004G018082E2LogValue q11EdgeS004G018082E2AtanValue q11EdgeS004G018082E2
    q11EdgeS004G018082E2LogArgument_exact q11EdgeS004G018082E2AtanArgument_exact q11EdgeS004G018082E2LogValue_exact q11EdgeS004G018082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082E2U = N3.frac (129619224113714145929) (1425974688813266605000) := rfl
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
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (129619224113714145929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129619224113714145929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082E2LogValue.lo = N3.frac (-607391344917) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082E2LogValue.hi = N3.frac (-607391344915) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-607391344917 : Int) * (2199023255552 : Int) = (-607391344917 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.lo) = N3.frac (-607391344917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-607391344915 : Int) * (2199023255552 : Int) = (-607391344915 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.hi) = N3.frac (-607391344915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082E2AtanValue.lo = N3.frac (132056066309) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082E2AtanValue.hi = N3.frac (132056066311) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-607391344917 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2806414600469 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2806414600469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129619224113714145929 : Int) * (-2806414600469 : Int) * (3135751502528899645134822440960000 : Int) = (-363765283054190855471008097840701 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.lo) - (1 : Rat))) = N3.frac (-363765283054190855471008097840701) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (132056066309 : Int) * (4899611722701405695523160064 : Int) = (443224715394950356623359375 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.lo) = N3.frac (443224715394950356623359375) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-363765283054190855471008097840701 : Int) * 4899611722701405695523160064 + (443224715394950356623359375 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (-80101465201422627232058097840701 : Int) * 3135751502528899645134822440960000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.lo)) = N3.frac (-80101465201422627232058097840701) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-607391344915 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2806414600467 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2806414600467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129619224113714145929 : Int) * (-2806414600467 : Int) * (3135751502528899645134822440960000 : Int) = (-363765283053931617022780669548843 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.hi) - (1 : Rat))) = N3.frac (-363765283053931617022780669548843) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (376893209438569668886396928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (132056066311 : Int) * (376893209438569668886396928 : Int) = (34094208877051002418515625 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.hi) = N3.frac (34094208877051002418515625) (376893209438569668886396928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (376893209438569668886396928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-363765283053931617022780669548843 : Int) * 376893209438569668886396928 + (34094208877051002418515625 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (-80101465196867276900730669548843 : Int) * 3135751502528899645134822440960000 * 376893209438569668886396928 := rfl
  have hBridge77 : ((q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.hi)) = N3.frac (-80101465196867276900730669548843) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-28086566273 : Int) * 3135751502528899645134822440960000 ≤ (-80101465201422627232058097840701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578454402006708060679242487169024 rfl
  have hInt80 : (-80101465201422627232058097840701 : Int) * 1099511627776 < ((-28086566273 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2557297100522191584455579953790975 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.lo))) = N3.frac (-28086566273) 1099511627776 := root129_rdn_cert (-28086566273 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-28086566271 : Int)-1) * 3135751502528899645134822440960000 < (-80101465196867276900730669548843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2451363557365570023561124833656831 rfl
  have hInt84 : (-80101465196867276900730669548843 : Int) * 1099511627776 ≤ (-28086566271 : Int) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684387945163329621573697607303168 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.hi))) = N3.frac (-28086566271) 1099511627776 := root129_rup_cert (-28086566271 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082E2.g.lo = N3.frac (-28086566273) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-28086566273 : Int) * 1099511627776 = (-28086566273 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.lo))) = q11EdgeS004G018082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082E2.g.hi = N3.frac (-28086566271) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-28086566271 : Int) * 1099511627776 = (-28086566271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082E2AtanValue.hi))) = q11EdgeS004G018082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082E2.l.lo = N3.frac (-607391344917) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-607391344917 : Int) * 2199023255552 = (-607391344917 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.lo) = q11EdgeS004G018082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082E2.l.hi = N3.frac (-607391344915) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-607391344915 : Int) * 2199023255552 = (-607391344915 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082E2LogValue.hi) = q11EdgeS004G018082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082E2.a.lo = N3.frac (132056066309) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (132056066309 : Int) * 1099511627776 = (132056066309 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082E2AtanValue.lo = q11EdgeS004G018082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082E2.a.hi = N3.frac (132056066311) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (132056066311 : Int) * 1099511627776 = (132056066311 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082E2AtanValue.hi = q11EdgeS004G018082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082E2_exact : edge (q11EdgeS004G018082X - 2) q11EdgeS004G018082Y = q11EdgeS004G018082E2 := by
  rw [q11EdgeS004G018082E2U_exact]
  exact q11EdgeS004G018082E2AtU_exact

end Li2Lean.P0.Q11Data
end
