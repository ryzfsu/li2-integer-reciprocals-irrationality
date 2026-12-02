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
def q11EdgeS004G018082F00U : Rat := ((3694555946146880658429 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082F00LogArgument : Rat := ((14803279721216336790024712865488536568748041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082F00AtanArgument : Rat := ((3694555946146880658429 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082F00U_exact : q11EdgeS004G018082X + frequencyEdge 0 = q11EdgeS004G018082F00U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 2 + (1 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (3694555946146880658429 : Int) * 1425974688813266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G018082X + frequencyEdge 0) = N3.frac (3694555946146880658429) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082F00U = N3.frac (3694555946146880658429) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3694555946146880658429 : Int) * 1425974688813266605000 = (3694555946146880658429 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X + frequencyEdge 0) = q11EdgeS004G018082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082F00LogArgument_exact : q11EdgeS004G018082F00U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082F00LogArgument := by
  have hBridge1 : q11EdgeS004G018082F00U = N3.frac (3694555946146880658429) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3694555946146880658429 : Int) * (3694555946146880658429 : Int) * (2033403813136092531312791050808226025000000 : Int) = (13649743639209272535924087865488536568748041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082F00U * q11EdgeS004G018082F00U) = N3.frac (13649743639209272535924087865488536568748041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00U ^ 2) = (q11EdgeS004G018082F00U * q11EdgeS004G018082F00U) := pow_two q11EdgeS004G018082F00U
  have hBridge8 : (q11EdgeS004G018082F00U ^ 2) = N3.frac (13649743639209272535924087865488536568748041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13649743639209272535924087865488536568748041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (14803279721216336790024712865488536568748041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082F00U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (14803279721216336790024712865488536568748041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082F00LogArgument = N3.frac (14803279721216336790024712865488536568748041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14803279721216336790024712865488536568748041 : Int) * 2033403813136092531312791050808226025000000 = (14803279721216336790024712865488536568748041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082F00U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082F00AtanArgument_exact : q11EdgeS004G018082F00U / q11EdgeS004G018082Y = q11EdgeS004G018082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G018082F00U = N3.frac (3694555946146880658429) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3694555946146880658429 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (3694555946146880658429 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082F00U / q11EdgeS004G018082Y) = N3.frac (3694555946146880658429) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082F00AtanArgument = N3.frac (3694555946146880658429) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694555946146880658429 : Int) * 1074027970775000000000 = (3694555946146880658429 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082F00U / q11EdgeS004G018082Y) = q11EdgeS004G018082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082F00LogK : Int := 3
def q11EdgeS004G018082F00LogDown : Rat := ((500281168869 : Rat) / 549755813888)
def q11EdgeS004G018082F00LogUp : Rat := ((1000562337739 : Rat) / 1099511627776)
def q11EdgeS004G018082F00LogY : Rat := ((-49474645019 : Rat) / 1050036982757)
theorem q11EdgeS004G018082F00LogK_exact : logRed q11EdgeS004G018082F00LogArgument = q11EdgeS004G018082F00LogK := by
  have hBridge1 : q11EdgeS004G018082F00LogArgument = N3.frac (14803279721216336790024712865488536568748041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (234359501759166120796876385927343333789561 : Int) * 14803279721216336790024712865488536568748041 + (-1706148693856921645126277211861600273854237 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082F00LogArgument.num = (14803279721216336790024712865488536568748041 : Int) ∧ q11EdgeS004G018082F00LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (234359501759166120796876385927343333789561) (-1706148693856921645126277211861600273854237) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14803279721216336790024712865488536568748041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14803279721216336790024712865488536568748041 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14803279721216336790024712865488536568748041 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16267230505088740250502328406465808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14803279721216336790024712865488536568748041 : Int) * 1 * (16267230505088740250502328406465808200000000 : Int) = (14803279721216336790024712865488536568748041 : Int) * 2033403813136092531312791050808226025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082F00LogArgument / pow2z (3 : Int)) = N3.frac (14803279721216336790024712865488536568748041) (16267230505088740250502328406465808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16267230505088740250502328406465808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16267230505088740250502328406465808199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14803279721216336790024712865488536568748041 : Int) * 3 ≤ (4 : Int) * 16267230505088740250502328406465808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20659082856705950631935175029397623093755877 rfl
  have hBridge42 : (q11EdgeS004G018082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16267230505088740250502328406465808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16267230505088740250502328406465808199999999 rfl
  have hInt45 : (2 : Int) * 16267230505088740250502328406465808200000000 ≤ (14803279721216336790024712865488536568748041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11875378153471529869069481783533993306244123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G018082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14803279721216336790024712865488536568748041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G018082F00LogDown_exact : rdn (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK) = q11EdgeS004G018082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogArgument = N3.frac (14803279721216336790024712865488536568748041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16267230505088740250502328406465808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14803279721216336790024712865488536568748041 : Int) * 1 * (16267230505088740250502328406465808200000000 : Int) = (14803279721216336790024712865488536568748041 : Int) * 2033403813136092531312791050808226025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK) = N3.frac (14803279721216336790024712865488536568748041) (16267230505088740250502328406465808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16267230505088740250502328406465808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1000562337738 : Int) * 16267230505088740250502328406465808200000000 ≤ (14803279721216336790024712865488536568748041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3529496459841322814676849014730438721186816 rfl
  have hInt18 : (14803279721216336790024712865488536568748041 : Int) * 1099511627776 < ((1000562337738 : Int)+1) * 16267230505088740250502328406465808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12737734045247417435825479391735369478813183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK)) = N3.frac (1000562337738) 1099511627776 := root129_rdn_cert (1000562337738 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F00LogDown = N3.frac (500281168869) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1000562337738 : Int) * 549755813888 = (500281168869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK)) = q11EdgeS004G018082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F00LogUp_exact : rup (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK) = q11EdgeS004G018082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogArgument = N3.frac (14803279721216336790024712865488536568748041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16267230505088740250502328406465808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14803279721216336790024712865488536568748041 : Int) * 1 * (16267230505088740250502328406465808200000000 : Int) = (14803279721216336790024712865488536568748041 : Int) * 2033403813136092531312791050808226025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK) = N3.frac (14803279721216336790024712865488536568748041) (16267230505088740250502328406465808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16267230505088740250502328406465808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1000562337739 : Int)-1) * 16267230505088740250502328406465808200000000 < (14803279721216336790024712865488536568748041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3529496459841322814676849014730438721186815 rfl
  have hInt18 : (14803279721216336790024712865488536568748041 : Int) * 1099511627776 ≤ (1000562337739 : Int) * 16267230505088740250502328406465808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12737734045247417435825479391735369478813184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK)) = N3.frac (1000562337739) 1099511627776 := root129_rup_cert (1000562337739 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F00LogUp = N3.frac (1000562337739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1000562337739 : Int) * 1099511627776 = (1000562337739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082F00LogArgument / pow2z q11EdgeS004G018082F00LogK)) = q11EdgeS004G018082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F00LogY_exact : logCoordinate q11EdgeS004G018082F00LogDown = q11EdgeS004G018082F00LogY := by
  have hBridge1 : q11EdgeS004G018082F00LogDown = N3.frac (500281168869) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((500281168869 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-49474645019 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082F00LogDown - (1 : Rat)) = N3.frac (-49474645019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((500281168869 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1050036982757 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082F00LogDown + (1 : Rat)) = N3.frac (1050036982757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49474645019 : Int) * 549755813888 * (1050036982757 : Int) = (-49474645019 : Int) * 549755813888 * (1050036982757 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082F00LogDown - (1 : Rat)) / (q11EdgeS004G018082F00LogDown + (1 : Rat))) = N3.frac (-49474645019) (1050036982757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082F00LogDown = ((q11EdgeS004G018082F00LogDown - (1 : Rat)) / (q11EdgeS004G018082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082F00LogDown = N3.frac (-49474645019) (1050036982757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt23 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49474645019 : Int) * 1050036982757 = (-49474645019 : Int) * 1050036982757 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082F00LogDown = q11EdgeS004G018082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082F00LogH0 : Rat := ((807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516 : Rat) / 806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255)
def q11EdgeS004G018082F00LogH1 : Rat := ((244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901 : Rat) / 731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495)
def q11EdgeS004G018082F00LogH2 : Rat := ((132908293814468816862823326635662033142137415751297401739346836901060041376 : Rat) / 663487539674191672677476652954872333711593924047005783288815518335718921255)
def q11EdgeS004G018082F00LogH3 : Rat := ((17222894310200690102092804376931825647549168868425 : Rat) / 120352073262695732009632833580951635228678303579699)
def q11EdgeS004G018082F00LogH4 : Rat := ((12150383981229472022124788 : Rat) / 109155188850585007216783851)
def q11EdgeS004G018082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F00LogP1 : Rat := ((2447740499756061510361 : Rat) / 1102577665157424315321049)
def q11EdgeS004G018082F00LogP2 : Rat := ((5991433554146053758863084627727356510350321 : Rat) / 1215677507703997293026594278595471062915942460401)
def q11EdgeS004G018082F00LogP3 : Rat := ((14665474562080697448775592117866513914442699971483549024481175881 : Rat) / 1340378868028670045813084147383580472144634189993951077351142461284280649)
def q11EdgeS004G018082F00LogP4 : Rat := ((35897276033747213699101551961492601191114660978245798131505140372379530620002144803041 : Rat) / 1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801)
def q11EdgeS004G018082F00LogP5 : Rat := ((87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801 : Rat) / 1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249)
def q11EdgeS004G018082F00LogP6 : Rat := ((215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161 : Rat) / 1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201)
theorem q11EdgeS004G018082F00LogH6_exact : hsum (q11EdgeS004G018082F00LogY ^ 2) 6 0 = q11EdgeS004G018082F00LogH6 := by
  have hBridge1 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt2 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge6 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge8 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082F00LogH5_exact : hsum (q11EdgeS004G018082F00LogY ^ 2) 5 1 = q11EdgeS004G018082F00LogH5 := by
  have hBridge1 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt2 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge6 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge8 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447740499756061510361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1102577665157424315321049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH6)) = q11EdgeS004G018082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 5 0 q11EdgeS004G018082F00LogH6 q11EdgeS004G018082F00LogH5 q11EdgeS004G018082F00LogH6_exact hBridge32
theorem q11EdgeS004G018082F00LogH4_exact : hsum (q11EdgeS004G018082F00LogY ^ 2) 4 2 = q11EdgeS004G018082F00LogH4 := by
  have hBridge1 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt2 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge6 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge8 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogH4 = N3.frac (12150383981229472022124788) (109155188850585007216783851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12128354316731667468531539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447740499756061510361 : Int) * (1 : Int) * (12128354316731667468531539 : Int) = (2447740499756061510361 : Int) * 1102577665157424315321049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH5) = N3.frac (2447740499756061510361) (12128354316731667468531539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12128354316731667468531539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109155188850585007216783851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12128354316731667468531539 + (2447740499756061510361 : Int) * 9) * (109155188850585007216783851 : Int) = (12150383981229472022124788 : Int) * 9 * 12128354316731667468531539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH5)) = N3.frac (12150383981229472022124788) (109155188850585007216783851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109155188850585007216783851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109155188850585007216783851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12150383981229472022124788 : Int) * 109155188850585007216783851 = (12150383981229472022124788 : Int) * 109155188850585007216783851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH5)) = q11EdgeS004G018082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 4 1 q11EdgeS004G018082F00LogH5 q11EdgeS004G018082F00LogH4 q11EdgeS004G018082F00LogH5_exact hBridge32
theorem q11EdgeS004G018082F00LogH3_exact : hsum (q11EdgeS004G018082F00LogY ^ 2) 3 3 = q11EdgeS004G018082F00LogH3 := by
  have hBridge1 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt2 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge6 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge8 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogH3 = N3.frac (17222894310200690102092804376931825647549168868425) (120352073262695732009632833580951635228678303579699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F00LogH4 = N3.frac (12150383981229472022124788) (109155188850585007216783851) := rfl
  have hInt19 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109155188850585007216783851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120352073262695732009632833580951635228678303579699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447740499756061510361 : Int) * (12150383981229472022124788 : Int) * (120352073262695732009632833580951635228678303579699 : Int) = (29740986958442672145256722510163472023696928468 : Int) * 1102577665157424315321049 * 109155188850585007216783851 := rfl
  have hBridge23 : ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH4) = N3.frac (29740986958442672145256722510163472023696928468) (120352073262695732009632833580951635228678303579699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120352073262695732009632833580951635228678303579699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120352073262695732009632833580951635228678303579699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120352073262695732009632833580951635228678303579699 + (29740986958442672145256722510163472023696928468 : Int) * 7) * (120352073262695732009632833580951635228678303579699 : Int) = (17222894310200690102092804376931825647549168868425 : Int) * 7 * 120352073262695732009632833580951635228678303579699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH4)) = N3.frac (17222894310200690102092804376931825647549168868425) (120352073262695732009632833580951635228678303579699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120352073262695732009632833580951635228678303579699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120352073262695732009632833580951635228678303579699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17222894310200690102092804376931825647549168868425 : Int) * 120352073262695732009632833580951635228678303579699 = (17222894310200690102092804376931825647549168868425 : Int) * 120352073262695732009632833580951635228678303579699 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH4)) = q11EdgeS004G018082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 3 2 q11EdgeS004G018082F00LogH4 q11EdgeS004G018082F00LogH3 q11EdgeS004G018082F00LogH4_exact hBridge32
theorem q11EdgeS004G018082F00LogH2_exact : hsum (q11EdgeS004G018082F00LogY ^ 2) 2 4 = q11EdgeS004G018082F00LogH2 := by
  have hBridge1 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt2 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge6 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge8 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogH2 = N3.frac (132908293814468816862823326635662033142137415751297401739346836901060041376) (663487539674191672677476652954872333711593924047005783288815518335718921255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F00LogH3 = N3.frac (17222894310200690102092804376931825647549168868425) (120352073262695732009632833580951635228678303579699) := rfl
  have hInt19 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120352073262695732009632833580951635228678303579699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132697507934838334535495330590974466742318784809401156657763103667143784251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447740499756061510361 : Int) * (17222894310200690102092804376931825647549168868425 : Int) * (132697507934838334535495330590974466742318784809401156657763103667143784251 : Int) = (42157175926096465465599208937513279963726188379249016316746646783251425 : Int) * 1102577665157424315321049 * 120352073262695732009632833580951635228678303579699 := rfl
  have hBridge23 : ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH3) = N3.frac (42157175926096465465599208937513279963726188379249016316746646783251425) (132697507934838334535495330590974466742318784809401156657763103667143784251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132697507934838334535495330590974466742318784809401156657763103667143784251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (663487539674191672677476652954872333711593924047005783288815518335718921255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132697507934838334535495330590974466742318784809401156657763103667143784251 + (42157175926096465465599208937513279963726188379249016316746646783251425 : Int) * 5) * (663487539674191672677476652954872333711593924047005783288815518335718921255 : Int) = (132908293814468816862823326635662033142137415751297401739346836901060041376 : Int) * 5 * 132697507934838334535495330590974466742318784809401156657763103667143784251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH3)) = N3.frac (132908293814468816862823326635662033142137415751297401739346836901060041376) (663487539674191672677476652954872333711593924047005783288815518335718921255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (663487539674191672677476652954872333711593924047005783288815518335718921255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (663487539674191672677476652954872333711593924047005783288815518335718921255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132908293814468816862823326635662033142137415751297401739346836901060041376 : Int) * 663487539674191672677476652954872333711593924047005783288815518335718921255 = (132908293814468816862823326635662033142137415751297401739346836901060041376 : Int) * 663487539674191672677476652954872333711593924047005783288815518335718921255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH3)) = q11EdgeS004G018082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 2 3 q11EdgeS004G018082F00LogH3 q11EdgeS004G018082F00LogH2 q11EdgeS004G018082F00LogH3_exact hBridge32
theorem q11EdgeS004G018082F00LogH1_exact : hsum (q11EdgeS004G018082F00LogY ^ 2) 1 5 = q11EdgeS004G018082F00LogH1 := by
  have hBridge1 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt2 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge6 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge8 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogH1 = N3.frac (244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901) (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F00LogH2 = N3.frac (132908293814468816862823326635662033142137415751297401739346836901060041376) (663487539674191672677476652954872333711593924047005783288815518335718921255) := rfl
  have hInt19 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (663487539674191672677476652954872333711593924047005783288815518335718921255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447740499756061510361 : Int) * (132908293814468816862823326635662033142137415751297401739346836901060041376 : Int) * (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) = (325325013523153360568617631680258286285551053500239615175607599594617877255694270228683712696736 : Int) * 1102577665157424315321049 * 663487539674191672677476652954872333711593924047005783288815518335718921255 := rfl
  have hBridge23 : ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH2) = N3.frac (325325013523153360568617631680258286285551053500239615175607599594617877255694270228683712696736) (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 + (325325013523153360568617631680258286285551053500239615175607599594617877255694270228683712696736 : Int) * 3) * (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) = (244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901 : Int) * 3 * 731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH2)) = N3.frac (244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901) (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901 : Int) * 731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 = (244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901 : Int) * 731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH2)) = q11EdgeS004G018082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 1 4 q11EdgeS004G018082F00LogH2 q11EdgeS004G018082F00LogH1 q11EdgeS004G018082F00LogH2_exact hBridge32
theorem q11EdgeS004G018082F00LogH0_exact : hsum (q11EdgeS004G018082F00LogY ^ 2) 0 6 = q11EdgeS004G018082F00LogH0 := by
  have hBridge1 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt2 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge6 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge8 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F00LogH0 = N3.frac (807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516) (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F00LogH1 = N3.frac (244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901) (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495) := rfl
  have hInt19 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447740499756061510361 : Int) * (244174172465194548987379772458951601092343790121981198180880162859264299259961758980985863471028901 : Int) * (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) = (597675010937478059095631198352283202967837992309206152296969799218617584247183149028809051034788582393857447856741943261 : Int) * 1102577665157424315321049 * 731546542355014186880433464481814028418174717205442875697113665779009044148118194132271539274996495 := rfl
  have hBridge23 : ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH1) = N3.frac (597675010937478059095631198352283202967837992309206152296969799218617584247183149028809051034788582393857447856741943261) (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 + (597675010937478059095631198352283202967837992309206152296969799218617584247183149028809051034788582393857447856741943261 : Int) * 1) * (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) = (807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516 : Int) * 1 * 806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH1)) = N3.frac (807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516) (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516 : Int) * 806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 = (807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516 : Int) * 806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F00LogY ^ 2) * q11EdgeS004G018082F00LogH1)) = q11EdgeS004G018082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 0 5 q11EdgeS004G018082F00LogH1 q11EdgeS004G018082F00LogH0 q11EdgeS004G018082F00LogH1_exact hBridge32
theorem q11EdgeS004G018082F00LogP0_exact : (q11EdgeS004G018082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F00LogP0 := by
  have hBridge1 : q11EdgeS004G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082F00LogP1_exact : (q11EdgeS004G018082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F00LogP1 := by
  have hBridge1 : q11EdgeS004G018082F00LogP1 = N3.frac (2447740499756061510361) (1102577665157424315321049) := rfl
  have hBridge2 : q11EdgeS004G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt4 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge8 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge10 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2447740499756061510361 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1 * 1102577665157424315321049 := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogP0 * (q11EdgeS004G018082F00LogY ^ 2)) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2447740499756061510361 : Int) * 1102577665157424315321049 = (2447740499756061510361 : Int) * 1102577665157424315321049 := rfl
  have hBridge19 : (q11EdgeS004G018082F00LogP0 * (q11EdgeS004G018082F00LogY ^ 2)) = q11EdgeS004G018082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 0 q11EdgeS004G018082F00LogP0 q11EdgeS004G018082F00LogP1 q11EdgeS004G018082F00LogP0_exact hBridge19
theorem q11EdgeS004G018082F00LogP2_exact : (q11EdgeS004G018082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F00LogP2 := by
  have hBridge1 : q11EdgeS004G018082F00LogP2 = N3.frac (5991433554146053758863084627727356510350321) (1215677507703997293026594278595471062915942460401) := rfl
  have hBridge2 : q11EdgeS004G018082F00LogP1 = N3.frac (2447740499756061510361) (1102577665157424315321049) := rfl
  have hBridge3 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt4 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge8 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge10 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge9.trans hBridge8
  have hInt11 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1215677507703997293026594278595471062915942460401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2447740499756061510361 : Int) * (2447740499756061510361 : Int) * (1215677507703997293026594278595471062915942460401 : Int) = (5991433554146053758863084627727356510350321 : Int) * 1102577665157424315321049 * 1102577665157424315321049 := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogP1 * (q11EdgeS004G018082F00LogY ^ 2)) = N3.frac (5991433554146053758863084627727356510350321) (1215677507703997293026594278595471062915942460401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1215677507703997293026594278595471062915942460401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1215677507703997293026594278595471062915942460401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5991433554146053758863084627727356510350321 : Int) * 1215677507703997293026594278595471062915942460401 = (5991433554146053758863084627727356510350321 : Int) * 1215677507703997293026594278595471062915942460401 := rfl
  have hBridge19 : (q11EdgeS004G018082F00LogP1 * (q11EdgeS004G018082F00LogY ^ 2)) = q11EdgeS004G018082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 1 q11EdgeS004G018082F00LogP1 q11EdgeS004G018082F00LogP2 q11EdgeS004G018082F00LogP1_exact hBridge19
theorem q11EdgeS004G018082F00LogP3_exact : (q11EdgeS004G018082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F00LogP3 := by
  have hBridge1 : q11EdgeS004G018082F00LogP3 = N3.frac (14665474562080697448775592117866513914442699971483549024481175881) (1340378868028670045813084147383580472144634189993951077351142461284280649) := rfl
  have hBridge2 : q11EdgeS004G018082F00LogP2 = N3.frac (5991433554146053758863084627727356510350321) (1215677507703997293026594278595471062915942460401) := rfl
  have hBridge3 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt4 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge8 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge10 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge9.trans hBridge8
  have hInt11 : (1215677507703997293026594278595471062915942460401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1340378868028670045813084147383580472144634189993951077351142461284280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5991433554146053758863084627727356510350321 : Int) * (2447740499756061510361 : Int) * (1340378868028670045813084147383580472144634189993951077351142461284280649 : Int) = (14665474562080697448775592117866513914442699971483549024481175881 : Int) * 1215677507703997293026594278595471062915942460401 * 1102577665157424315321049 := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogP2 * (q11EdgeS004G018082F00LogY ^ 2)) = N3.frac (14665474562080697448775592117866513914442699971483549024481175881) (1340378868028670045813084147383580472144634189993951077351142461284280649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1340378868028670045813084147383580472144634189993951077351142461284280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1340378868028670045813084147383580472144634189993951077351142461284280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14665474562080697448775592117866513914442699971483549024481175881 : Int) * 1340378868028670045813084147383580472144634189993951077351142461284280649 = (14665474562080697448775592117866513914442699971483549024481175881 : Int) * 1340378868028670045813084147383580472144634189993951077351142461284280649 := rfl
  have hBridge19 : (q11EdgeS004G018082F00LogP2 * (q11EdgeS004G018082F00LogY ^ 2)) = q11EdgeS004G018082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 2 q11EdgeS004G018082F00LogP2 q11EdgeS004G018082F00LogP3 q11EdgeS004G018082F00LogP2_exact hBridge19
theorem q11EdgeS004G018082F00LogP4_exact : (q11EdgeS004G018082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F00LogP4 := by
  have hBridge1 : q11EdgeS004G018082F00LogP4 = N3.frac (35897276033747213699101551961492601191114660978245798131505140372379530620002144803041) (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801) := rfl
  have hBridge2 : q11EdgeS004G018082F00LogP3 = N3.frac (14665474562080697448775592117866513914442699971483549024481175881) (1340378868028670045813084147383580472144634189993951077351142461284280649) := rfl
  have hBridge3 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt4 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge8 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge10 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge9.trans hBridge8
  have hInt11 : (1340378868028670045813084147383580472144634189993951077351142461284280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14665474562080697448775592117866513914442699971483549024481175881 : Int) * (2447740499756061510361 : Int) * (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 : Int) = (35897276033747213699101551961492601191114660978245798131505140372379530620002144803041 : Int) * 1340378868028670045813084147383580472144634189993951077351142461284280649 * 1102577665157424315321049 := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogP3 * (q11EdgeS004G018082F00LogY ^ 2)) = N3.frac (35897276033747213699101551961492601191114660978245798131505140372379530620002144803041) (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35897276033747213699101551961492601191114660978245798131505140372379530620002144803041 : Int) * 1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 = (35897276033747213699101551961492601191114660978245798131505140372379530620002144803041 : Int) * 1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 := rfl
  have hBridge19 : (q11EdgeS004G018082F00LogP3 * (q11EdgeS004G018082F00LogY ^ 2)) = q11EdgeS004G018082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 3 q11EdgeS004G018082F00LogP3 q11EdgeS004G018082F00LogP4 q11EdgeS004G018082F00LogP3_exact hBridge19
theorem q11EdgeS004G018082F00LogP5_exact : (q11EdgeS004G018082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F00LogP5 := by
  have hBridge1 : q11EdgeS004G018082F00LogP5 = N3.frac (87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801) (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249) := rfl
  have hBridge2 : q11EdgeS004G018082F00LogP4 = N3.frac (35897276033747213699101551961492601191114660978245798131505140372379530620002144803041) (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801) := rfl
  have hBridge3 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt4 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge8 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge10 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge9.trans hBridge8
  have hInt11 : (1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35897276033747213699101551961492601191114660978245798131505140372379530620002144803041 : Int) * (2447740499756061510361 : Int) * (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 : Int) = (87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801 : Int) * 1477871802737402397738249423195583895794292357990793688276997304604058675046703422489437453080801 * 1102577665157424315321049 := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogP4 * (q11EdgeS004G018082F00LogY ^ 2)) = N3.frac (87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801) (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801 : Int) * 1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 = (87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801 : Int) * 1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 := rfl
  have hBridge19 : (q11EdgeS004G018082F00LogP4 * (q11EdgeS004G018082F00LogY ^ 2)) = q11EdgeS004G018082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 4 q11EdgeS004G018082F00LogP4 q11EdgeS004G018082F00LogP5 q11EdgeS004G018082F00LogP4_exact hBridge19
theorem q11EdgeS004G018082F00LogP6_exact : (q11EdgeS004G018082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F00LogP6 := by
  have hBridge1 : q11EdgeS004G018082F00LogP6 = N3.frac (215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161) (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201) := rfl
  have hBridge2 : q11EdgeS004G018082F00LogP5 = N3.frac (87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801) (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249) := rfl
  have hBridge3 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hInt4 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge8 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge10 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge9.trans hBridge8
  have hInt11 : (1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87867216378725694435619114645716477589072212797587976255406647815761006225366415189344902414305605325807801 : Int) * (2447740499756061510361 : Int) * (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 : Int) = (215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161 : Int) * 1629468441664198700541860291954925497273651333288800265844486801245552917217770016300775747040000995783066141950453080249 * 1102577665157424315321049 := rfl
  have hBridge15 : (q11EdgeS004G018082F00LogP5 * (q11EdgeS004G018082F00LogY ^ 2)) = N3.frac (215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161) (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161 : Int) * 1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 = (215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161 : Int) * 1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 := rfl
  have hBridge19 : (q11EdgeS004G018082F00LogP5 * (q11EdgeS004G018082F00LogY ^ 2)) = q11EdgeS004G018082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00LogY ^ 2) 5 q11EdgeS004G018082F00LogP5 q11EdgeS004G018082F00LogP6 q11EdgeS004G018082F00LogP5_exact hBridge19
def q11EdgeS004G018082F00LogPositive : QI := ⟨((2182681890313 : Rat) / 1099511627776), ((2182681890315 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082F00LogPositive_exact : logPos q11EdgeS004G018082F00LogArgument q11EdgeS004G018082F00LogK = q11EdgeS004G018082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082F00LogArgument q11EdgeS004G018082F00LogK q11EdgeS004G018082F00LogDown q11EdgeS004G018082F00LogUp q11EdgeS004G018082F00LogY q11EdgeS004G018082F00LogH0 q11EdgeS004G018082F00LogP6 q11EdgeS004G018082F00LogPositive
    q11EdgeS004G018082F00LogDown_exact q11EdgeS004G018082F00LogUp_exact q11EdgeS004G018082F00LogY_exact q11EdgeS004G018082F00LogH0_exact q11EdgeS004G018082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F00LogDown = N3.frac (500281168869) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082F00LogUp = N3.frac (1000562337739) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082F00LogY = N3.frac (-49474645019) (1050036982757) := rfl
  have hBridge7 : q11EdgeS004G018082F00LogH0 = N3.frac (807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516) (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255) := rfl
  have hBridge8 : q11EdgeS004G018082F00LogP6 = N3.frac (215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161) (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (500281168869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500281168868 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1050036982757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1050036982756 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49474645019 : Int) * 1 < (0 : Int) * 1050036982757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49474645018 rfl
  have hBridge16 : q11EdgeS004G018082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082F00LogY) = N3.frac (49474645019) (1050036982757) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49474645019) (1050036982757))
  have hInt18 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49474645019 : Int) * (807184553634715834827316475716040404353425247970265337745317936415767311607043341217912803835835281495011597713331016666516 : Int) * (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 : Int) = (-39935169255897532123019719800421232849646936360080927852189746733463700936262427726903927093872932103321638416155084173618251803483804 : Int) * 1050036982757 * 806586878623778356768220844517688121150457409977956131593020966616548694022796158068883994784800492912617740265474274723255 := rfl
  have hBridge22 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0) = N3.frac (-39935169255897532123019719800421232849646936360080927852189746733463700936262427726903927093872932103321638416155084173618251803483804) (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-39935169255897532123019719800421232849646936360080927852189746733463700936262427726903927093872932103321638416155084173618251803483804 : Int) * (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 : Int) = (-79870338511795064246039439600842465699293872720161855704379493466927401872524855453807854187745864206643276832310168347236503606967608 : Int) * 1 * 846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) = N3.frac (-79870338511795064246039439600842465699293872720161855704379493466927401872524855453807854187745864206643276832310168347236503606967608) (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1886512729145533317480867912353940350836239305512224859192089593972182999193687860705585651713521749770719816896401510994643116616484999503502958893602311157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49474645019 : Int) * (215076144131036024608480000580357020361559950565180924112249978077904260682644763600767926337399025832205895733491310516456126161 : Int) * (1886512729145533317480867912353940350836239305512224859192089593972182999193687860705585651713521749770719816896401510994643116616484999503502958893602311157 : Int) = (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059 : Int) * 1050036982757 * 1796615509857818871105721709644421853929914215237877972432228076364063094861636118922263930023531261437901100504201458604400480489889865395861201 := rfl
  have hBridge32 : ((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) = N3.frac (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059) (1886512729145533317480867912353940350836239305512224859192089593972182999193687860705585651713521749770719816896401510994643116616484999503502958893602311157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1050036982757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49474645019 : Int) * (-49474645019 : Int) * (1102577665157424315321049 : Int) = (2447740499756061510361 : Int) * 1050036982757 * 1050036982757 := rfl
  have hBridge37 : (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) = N3.frac (2447740499756061510361) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082F00LogY ^ 2) = (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogY) := pow_two q11EdgeS004G018082F00LogY
  have hBridge39 : (q11EdgeS004G018082F00LogY ^ 2) = N3.frac (2447740499756061510361) (1102577665157424315321049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1102577665157424315321049 - (2447740499756061510361 : Int) * 1) * (1102577665157424315321049 : Int) = (1100129924657668253810688 : Int) * 1 * 1102577665157424315321049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2)) = N3.frac (1100129924657668253810688) (1102577665157424315321049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1886512729145533317480867912353940350836239305512224859192089593972182999193687860705585651713521749770719816896401510994643116616484999503502958893602311157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1102577665157424315321049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1882324639946596431565608011611204619898948685685421993035453108405543132968799059611673159545144293519721377514722262976875088195102763353773848106771677184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1100129924657668253810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059 : Int) * 1102577665157424315321049 * (1882324639946596431565608011611204619898948685685421993035453108405543132968799059611673159545144293519721377514722262976875088195102763353773848106771677184 : Int) = (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059 : Int) * 1886512729145533317480867912353940350836239305512224859192089593972182999193687860705585651713521749770719816896401510994643116616484999503502958893602311157 * (1100129924657668253810688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))) = N3.frac (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059) (1882324639946596431565608011611204619898948685685421993035453108405543132968799059611673159545144293519721377514722262976875088195102763353773848106771677184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1882324639946596431565608011611204619898948685685421993035453108405543132968799059611673159545144293519721377514722262976875088195102763353773848106771677184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059 : Int) * (941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 : Int) = (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059 : Int) * 1 * 1882324639946596431565608011611204619898948685685421993035453108405543132968799059611673159545144293519721377514722262976875088195102763353773848106771677184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2)))) = N3.frac (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059) (941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G018082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G018082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1000562337739 : Int) * 549755813888 - (500281168869 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G018082F00LogUp - q11EdgeS004G018082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1000562337738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (500281168869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1000562337738 : Int) = (1 : Int) * 1099511627776 * (500281168869 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082F00LogUp - q11EdgeS004G018082F00LogDown) / q11EdgeS004G018082F00LogDown) = N3.frac (1) (1000562337738) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17254642532843800622684740106436042349073696285449701602824986827050812052213991379773670629163822690597445960551620743954688308455108664076260274312073707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-79870338511795064246039439600842465699293872720161855704379493466927401872524855453807854187745864206643276832310168347236503606967608 : Int) * 941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 - (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059 : Int) * 846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035) * (17254642532843800622684740106436042349073696285449701602824986827050812052213991379773670629163822690597445960551620743954688308455108664076260274312073707520 : Int) = (-1627180546099325439394426201521253933408455537415350519038270123102754723602503859860262677534409505469123408949556126212561095276461482799065920803608885791 : Int) * 846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 * 941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) = N3.frac (-1627180546099325439394426201521253933408455537415350519038270123102754723602503859860262677534409505469123408949556126212561095276461482799065920803608885791) (17254642532843800622684740106436042349073696285449701602824986827050812052213991379773670629163822690597445960551620743954688308455108664076260274312073707520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17254642532843800622684740106436042349073696285449701602824986827050812052213991379773670629163822690597445960551620743954688308455108664076260274312073707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1645530942234401762264703760760883555323953274292917404444216425614434437962912691094748557011015194949860187583124231715649443479071489722848918372352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1627180546099325439394426201521253933408455537415350519038270123102754723602503859860262677534409505469123408949556126212561095276461482799065920803608885791 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 17254642532843800622684740106436042349073696285449701602824986827050812052213991379773670629163822690597445960551620743954688308455108664076260274312073707520) * (1645530942234401762264703760760883555323953274292917404444216425614434437962912691094748557011015194949860187583124231715649443479071489722848918372352000000000000000000000 : Int) = (3266605369904695163983625438089777573097443273421422552505172633359143621351210293285107833495959771173927156518366085815960293912988255482871999352868015338859234593256977 : Int) * 17254642532843800622684740106436042349073696285449701602824986827050812052213991379773670629163822690597445960551620743954688308455108664076260274312073707520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) + ((q11EdgeS004G018082F00LogK : Rat) * L2.lo)) = N3.frac (3266605369904695163983625438089777573097443273421422552505172633359143621351210293285107833495959771173927156518366085815960293912988255482871999352868015338859234593256977) (1645530942234401762264703760760883555323953274292917404444216425614434437962912691094748557011015194949860187583124231715649443479071489722848918372352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-79870338511795064246039439600842465699293872720161855704379493466927401872524855453807854187745864206643276832310168347236503606967608 : Int) * 941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 + (10640815882938287538205496485874077566672733587299514641963945374794845224741488293227165391343557626804797749133409217322768399703354242059 : Int) * 846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035) * (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 : Int) = (-4881541638297975147693531481352132597620753166097519223114115766361653554773520352147813311039516261419177179057329430109930881154370542892673795041860030883 : Int) * 846946052361498806296022105160387659649966574403686002299643379664680413656465678395102589650080833102171494842870115610009591381914035 * 941162319973298215782804005805602309949474342842710996517726554202771566484399529805836579772572146759860688757361131488437544097551381676886924053385838592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) = N3.frac (-4881541638297975147693531481352132597620753166097519223114115766361653554773520352147813311039516261419177179057329430109930881154370542892673795041860030883) (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1000562337738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4881541638297975147693531481352132597620753166097519223114115766361653554773520352147813311039516261419177179057329430109930881154370542892673795041860030883 : Int) * 1000562337738 + (1 : Int) * 51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560) * (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 : Int) = (-4881541638246240312545173210168709254167498939141023788524860910088160945235775088888133000032889852329584215332099054331320252812031267724934854935785017763 : Int) * 51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 * 1000562337738 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) + ((q11EdgeS004G018082F00LogUp - q11EdgeS004G018082F00LogDown) / q11EdgeS004G018082F00LogDown)) = N3.frac (-4881541638246240312545173210168709254167498939141023788524860910088160945235775088888133000032889852329584215332099054331320252812031267724934854935785017763) (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4936592826703205286794111282282650665971859822878752213332649276843303313888738073284245671033045584849580562749372695146948330437214469168546755117056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4881541638246240312545173210168709254167498939141023788524860910088160945235775088888133000032889852329584215332099054331320252812031267724934854935785017763 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560) * (4936592826703205286794111282282650665971859822878752213332649276843303313888738073284245671033045584849580562749372695146948330437214469168546755117056000000000000000000000 : Int) = (9799816109719019421946737098532051563864590708751411379070427866144664001184097471894061020804982183175077849329100688222735546223209853821191290860569532312915436330278349 : Int) * 51763927598531401868054220319308127047221088856349104808474960481152436156641974139321011887491468071792337881654862231864064925365325992228780822936221122560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) + ((q11EdgeS004G018082F00LogUp - q11EdgeS004G018082F00LogDown) / q11EdgeS004G018082F00LogDown)) + ((q11EdgeS004G018082F00LogK : Rat) * L2.hi)) = N3.frac (9799816109719019421946737098532051563864590708751411379070427866144664001184097471894061020804982183175077849329100688222735546223209853821191290860569532312915436330278349) (4936592826703205286794111282282650665971859822878752213332649276843303313888738073284245671033045584849580562749372695146948330437214469168546755117056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1645530942234401762264703760760883555323953274292917404444216425614434437962912691094748557011015194949860187583124231715649443479071489722848918372352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2182681890313 : Int) * 1645530942234401762264703760760883555323953274292917404444216425614434437962912691094748557011015194949860187583124231715649443479071489722848918372352000000000000000000000 ≤ (3266605369904695163983625438089777573097443273421422552505172633359143621351210293285107833495959771173927156518366085815960293912988255482871999352868015338859234593256977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017935338089217627447017699586232001659398734599333744402530373940616571531654662599809846530084784965454955950653523506890852010319275250831603489477254561428054738993152 rfl
  have hInt115 : (3266605369904695163983625438089777573097443273421422552505172633359143621351210293285107833495959771173927156518366085815960293912988255482871999352868015338859234593256977 : Int) * 1099511627776 < ((2182681890313 : Int)+1) * 1645530942234401762264703760760883555323953274292917404444216425614434437962912691094748557011015194949860187583124231715649443479071489722848918372352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627595604145184134817686061174651553664554539693583660041686051673817866431258028494938710480930409984405231632470708208758591468752214472017314882874745438571945261006847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) + ((q11EdgeS004G018082F00LogK : Rat) * L2.lo))) = N3.frac (2182681890313) 1099511627776 := root129_rdn_cert (2182681890313 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4936592826703205286794111282282650665971859822878752213332649276843303313888738073284245671033045584849580562749372695146948330437214469168546755117056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2182681890315 : Int)-1) * 4936592826703205286794111282282650665971859822878752213332649276843303313888738073284245671033045584849580562749372695146948330437214469168546755117056000000000000000000000 < (9799816109719019421946737098532051563864590708751411379070427866144664001184097471894061020804982183175077849329100688222735546223209853821191290860569532312915436330278349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3542126588646171442532902643552557296045747716616803575583373507784894695605839326378831773493864059528079972943796992272375749145346526392835905209097587741635464159821823 rfl
  have hInt119 : (9799816109719019421946737098532051563864590708751411379070427866144664001184097471894061020804982183175077849329100688222735546223209853821191290860569532312915436330278349 : Int) * 1099511627776 ≤ (2182681890315 : Int) * 4936592826703205286794111282282650665971859822878752213332649276843303313888738073284245671033045584849580562749372695146948330437214469168546755117056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1394466238057033844261208638730093369926112106261948637749275769058408618282898746905413897539181525321500589805575702874572581291867942775710849907958412258364535840178176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) + ((q11EdgeS004G018082F00LogUp - q11EdgeS004G018082F00LogDown) / q11EdgeS004G018082F00LogDown)) + ((q11EdgeS004G018082F00LogK : Rat) * L2.hi))) = N3.frac (2182681890315) 1099511627776 := root129_rup_cert (2182681890315 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082F00LogPositive.lo = N3.frac (2182681890313) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082F00LogPositive.hi = N3.frac (2182681890315) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2182681890313 : Int) * 1099511627776 = (2182681890313 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) + ((q11EdgeS004G018082F00LogK : Rat) * L2.lo))) = q11EdgeS004G018082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2182681890315 : Int) * 1099511627776 = (2182681890315 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082F00LogY * q11EdgeS004G018082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F00LogY) * q11EdgeS004G018082F00LogP6) / ((1 : Rat) - (q11EdgeS004G018082F00LogY ^ 2))))) + ((q11EdgeS004G018082F00LogUp - q11EdgeS004G018082F00LogDown) / q11EdgeS004G018082F00LogDown)) + ((q11EdgeS004G018082F00LogK : Rat) * L2.hi))) = q11EdgeS004G018082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082F00LogValue : QI := ⟨((2182681890313 : Rat) / 1099511627776), ((2182681890315 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082F00LogValue_exact : logI q11EdgeS004G018082F00LogArgument = q11EdgeS004G018082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082F00LogArgument q11EdgeS004G018082F00LogK q11EdgeS004G018082F00LogPositive q11EdgeS004G018082F00LogValue q11EdgeS004G018082F00LogK_exact q11EdgeS004G018082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F00LogArgument = N3.frac (14803279721216336790024712865488536568748041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (14803279721216336790024712865488536568748041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14803279721216336790024712865488536568748040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F00LogPositive.lo = N3.frac (2182681890313) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082F00LogPositive.hi = N3.frac (2182681890315) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082F00LogValue.lo = N3.frac (2182681890313) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082F00LogValue.hi = N3.frac (2182681890315) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2182681890313 : Int) * 1099511627776 = (2182681890313 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082F00LogPositive.lo = q11EdgeS004G018082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2182681890315 : Int) * 1099511627776 = (2182681890315 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082F00LogPositive.hi = q11EdgeS004G018082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082F00AtanMagnitude : Rat := ((3694555946146880658429 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082F00AtanReduced : Rat := ((1074027970775000000000 : Rat) / 3694555946146880658429)
def q11EdgeS004G018082F00AtanRatio : Rat := ((601555936953119341571 : Rat) / 15852251755362522633716)
def q11EdgeS004G018082F00AtanDown : Rat := ((10430974691 : Rat) / 274877906944)
def q11EdgeS004G018082F00AtanUp : Rat := ((41723898765 : Rat) / 1099511627776)
def q11EdgeS004G018082F00AtanIndex : Nat := 1
theorem q11EdgeS004G018082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082F00AtanArgument = q11EdgeS004G018082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082F00AtanArgument = N3.frac (3694555946146880658429) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (3694555946146880658429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3694555946146880658429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082F00AtanMagnitude = N3.frac (3694555946146880658429) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3694555946146880658429 : Int) * 1074027970775000000000 = (3694555946146880658429 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082F00AtanArgument = q11EdgeS004G018082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082F00AtanMagnitude = q11EdgeS004G018082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G018082F00AtanMagnitude = N3.frac (3694555946146880658429) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (3694555946146880658429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2620527975371880658428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (3694555946146880658429 : Int) = (1074027970775000000000 : Int) * 1 * (3694555946146880658429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082F00AtanMagnitude) = N3.frac (1074027970775000000000) (3694555946146880658429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082F00AtanReduced = N3.frac (1074027970775000000000) (3694555946146880658429) := rfl
  have hInt14 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 3694555946146880658429 = (1074027970775000000000 : Int) * 3694555946146880658429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082F00AtanMagnitude) = q11EdgeS004G018082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082F00AtanIndex_exact : atIdx q11EdgeS004G018082F00AtanReduced = q11EdgeS004G018082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G018082F00AtanReduced = N3.frac (1074027970775000000000) (3694555946146880658429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3694555946146880658429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3694555946146880658428 rfl
  have hInt12 : (1 : Int) * 3694555946146880658429 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897667820053119341571 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3694555946146880658429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3694555946146880658428 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1074027970775000000000 : Int) * 8 < (3 : Int) * 3694555946146880658429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2491444072240641975286 rfl
  have hBridge25 : q11EdgeS004G018082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G018082F00AtanIndex]
theorem q11EdgeS004G018082F00AtanRatio_exact : (q11EdgeS004G018082F00AtanReduced - (q11EdgeS004G018082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082F00AtanReduced * ((q11EdgeS004G018082F00AtanIndex : Rat) / 4)) = q11EdgeS004G018082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G018082F00AtanReduced = N3.frac (1074027970775000000000) (3694555946146880658429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G018082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G018082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14778223784587522633716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 4 - (1 : Int) * 3694555946146880658429) * (14778223784587522633716 : Int) = (601555936953119341571 : Int) * 3694555946146880658429 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082F00AtanReduced - ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (601555936953119341571) (14778223784587522633716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (3694555946146880658429 : Int) = (268506992693750000000 : Int) * 3694555946146880658429 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082F00AtanReduced * ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (3694555946146880658429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3694555946146880658429 + (268506992693750000000 : Int) * 1) * (3694555946146880658429 : Int) = (3963062938840630658429 : Int) * 1 * 3694555946146880658429 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082F00AtanReduced * ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3963062938840630658429) (3694555946146880658429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14778223784587522633716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3694555946146880658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15852251755362522633716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3963062938840630658429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (601555936953119341571 : Int) * 3694555946146880658429 * (15852251755362522633716 : Int) = (601555936953119341571 : Int) * 14778223784587522633716 * (3963062938840630658429 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082F00AtanReduced - ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F00AtanReduced * ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (601555936953119341571) (15852251755362522633716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082F00AtanRatio = N3.frac (601555936953119341571) (15852251755362522633716) := rfl
  have hInt35 : (15852251755362522633716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15852251755362522633716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (601555936953119341571 : Int) * 15852251755362522633716 = (601555936953119341571 : Int) * 15852251755362522633716 := rfl
  have hBridge38 : ((q11EdgeS004G018082F00AtanReduced - ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F00AtanReduced * ((q11EdgeS004G018082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082F00AtanDown_exact : rdn q11EdgeS004G018082F00AtanRatio = q11EdgeS004G018082F00AtanDown := by
  have hBridge1 : q11EdgeS004G018082F00AtanRatio = N3.frac (601555936953119341571) (15852251755362522633716) := rfl
  have hInt2 : 0 < (15852251755362522633716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41723898764 : Int) * 15852251755362522633716 ≤ (601555936953119341571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15453888562694517949072 rfl
  have hInt4 : (601555936953119341571 : Int) * 1099511627776 < ((41723898764 : Int)+1) * 15852251755362522633716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398363192668004684643 rfl
  have hBridge5 : (rdn q11EdgeS004G018082F00AtanRatio) = N3.frac (41723898764) 1099511627776 := root129_rdn_cert (41723898764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41723898764 : Int) * 274877906944 = (10430974691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082F00AtanRatio) = q11EdgeS004G018082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082F00AtanUp_exact : rup q11EdgeS004G018082F00AtanRatio = q11EdgeS004G018082F00AtanUp := by
  have hBridge1 : q11EdgeS004G018082F00AtanRatio = N3.frac (601555936953119341571) (15852251755362522633716) := rfl
  have hInt2 : 0 < (15852251755362522633716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41723898765 : Int)-1) * 15852251755362522633716 < (601555936953119341571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15453888562694517949071 rfl
  have hInt4 : (601555936953119341571 : Int) * 1099511627776 ≤ (41723898765 : Int) * 15852251755362522633716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398363192668004684644 rfl
  have hBridge5 : (rup q11EdgeS004G018082F00AtanRatio) = N3.frac (41723898765) 1099511627776 := root129_rup_cert (41723898765 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F00AtanUp = N3.frac (41723898765) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41723898765 : Int) * 1099511627776 = (41723898765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082F00AtanRatio) = q11EdgeS004G018082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082F00AtanH0 : Rat := ((8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G018082F00AtanH1 : Rat := ((37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G018082F00AtanH2 : Rat := ((298624754426072364246742390137434583574329061662522263640163162029631933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G018082F00AtanH3 : Rat := ((564557808137483744142087205057771543120458728815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G018082F00AtanH4 : Rat := ((830157253888019014701167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G018082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F00AtanP1 : Rat := ((108805233004282545481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G018082F00AtanP2 : Rat := ((11838578729116215717804944341796833521361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G018082F00AtanP3 : Rat := ((1288099317061032987091868590407342845584312630930013867519641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G018082F00AtanP4 : Rat := ((140151946325482913290575667404714716388378963005757944410786222796966571243292321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G018082F00AtanP5 : Rat := ((15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G018082F00AtanP6 : Rat := ((1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G018082F00AtanH6_exact : hsum (-q11EdgeS004G018082F00AtanDown ^ 2) 6 0 = q11EdgeS004G018082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge8 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (-108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082F00AtanH5_exact : hsum (-q11EdgeS004G018082F00AtanDown ^ 2) 5 1 = q11EdgeS004G018082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge8 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (-108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-108805233004282545481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH6)) = q11EdgeS004G018082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F00AtanDown ^ 2) 5 0 q11EdgeS004G018082F00AtanH6 q11EdgeS004G018082F00AtanH5 q11EdgeS004G018082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fd43b31d463a9086 : q11EdgeS004G018082F00AtanH4 = N3.frac (830157253888019014701167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanH4_exact : hsum (-q11EdgeS004G018082F00AtanDown ^ 2) 4 2 = q11EdgeS004G018082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge8 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (-108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F00AtanH4 = N3.frac (830157253888019014701167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fd43b31d463a9086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-108805233004282545481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-108805233004282545481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH5) = N3.frac (-108805233004282545481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-108805233004282545481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830157253888019014701167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH5)) = N3.frac (830157253888019014701167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830157253888019014701167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830157253888019014701167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH5)) = q11EdgeS004G018082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F00AtanDown ^ 2) 4 1 q11EdgeS004G018082F00AtanH5 q11EdgeS004G018082F00AtanH4 q11EdgeS004G018082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85c9daed13dd1297 : q11EdgeS004G018082F00AtanH3 = N3.frac (564557808137483744142087205057771543120458728815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanH3_exact : hsum (-q11EdgeS004G018082F00AtanDown ^ 2) 3 3 = q11EdgeS004G018082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge8 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (-108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F00AtanH3 = N3.frac (564557808137483744142087205057771543120458728815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_85c9daed13dd1297
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F00AtanH4 = N3.frac (830157253888019014701167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fd43b31d463a9086
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-108805233004282545481 : Int) * (830157253888019014701167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-90325453439481250999148406318361555301276327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH4) = N3.frac (-90325453439481250999148406318361555301276327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-90325453439481250999148406318361555301276327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564557808137483744142087205057771543120458728815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH4)) = N3.frac (564557808137483744142087205057771543120458728815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564557808137483744142087205057771543120458728815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564557808137483744142087205057771543120458728815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH4)) = q11EdgeS004G018082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F00AtanDown ^ 2) 3 2 q11EdgeS004G018082F00AtanH4 q11EdgeS004G018082F00AtanH3 q11EdgeS004G018082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f9921f45746078d : q11EdgeS004G018082F00AtanH2 = N3.frac (298624754426072364246742390137434583574329061662522263640163162029631933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanH2_exact : hsum (-q11EdgeS004G018082F00AtanDown ^ 2) 2 4 = q11EdgeS004G018082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge8 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (-108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F00AtanH2 = N3.frac (298624754426072364246742390137434583574329061662522263640163162029631933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2f9921f45746078d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F00AtanH3 = N3.frac (564557808137483744142087205057771543120458728815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_85c9daed13dd1297
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-108805233004282545481 : Int) * (564557808137483744142087205057771543120458728815 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-61426843858785959305094629487816266991919138921520806062733682735015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH3) = N3.frac (-61426843858785959305094629487816266991919138921520806062733682735015) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-61426843858785959305094629487816266991919138921520806062733682735015 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298624754426072364246742390137434583574329061662522263640163162029631933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH3)) = N3.frac (298624754426072364246742390137434583574329061662522263640163162029631933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298624754426072364246742390137434583574329061662522263640163162029631933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298624754426072364246742390137434583574329061662522263640163162029631933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH3)) = q11EdgeS004G018082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F00AtanDown ^ 2) 2 3 q11EdgeS004G018082F00AtanH3 q11EdgeS004G018082F00AtanH2 q11EdgeS004G018082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b937144526ecc900 : q11EdgeS004G018082F00AtanH1 = N3.frac (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanH1_exact : hsum (-q11EdgeS004G018082F00AtanDown ^ 2) 1 5 = q11EdgeS004G018082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge8 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (-108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F00AtanH1 = N3.frac (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b937144526ecc900
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F00AtanH2 = N3.frac (298624754426072364246742390137434583574329061662522263640163162029631933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2f9921f45746078d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-108805233004282545481 : Int) * (298624754426072364246742390137434583574329061662522263640163162029631933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-32491935986175458959309786201964344479917055817681462013685186069864926733958060022762444773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH2) = N3.frac (-32491935986175458959309786201964344479917055817681462013685186069864926733958060022762444773) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-32491935986175458959309786201964344479917055817681462013685186069864926733958060022762444773 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH2)) = N3.frac (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH2)) = q11EdgeS004G018082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F00AtanDown ^ 2) 1 4 q11EdgeS004G018082F00AtanH2 q11EdgeS004G018082F00AtanH1 q11EdgeS004G018082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b84ebbabe332d07a : q11EdgeS004G018082F00AtanH0 = N3.frac (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanH0_exact : hsum (-q11EdgeS004G018082F00AtanDown ^ 2) 0 6 = q11EdgeS004G018082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge8 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (-108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F00AtanH0 = N3.frac (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b84ebbabe332d07a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F00AtanH1 = N3.frac (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b937144526ecc900
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-108805233004282545481 : Int) * (37611932906675127415281566535603344071751218859128820449742190317999101492892504270246421063707 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-4092375123652229307025555369158737930415709012764471808130767913094140136486205776138103959034064992013801625958067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH1) = N3.frac (-4092375123652229307025555369158737930415709012764471808130767913094140136486205776138103959034064992013801625958067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-4092375123652229307025555369158737930415709012764471808130767913094140136486205776138103959034064992013801625958067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH1)) = N3.frac (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F00AtanDown ^ 2)) * q11EdgeS004G018082F00AtanH1)) = q11EdgeS004G018082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F00AtanDown ^ 2) 0 5 q11EdgeS004G018082F00AtanH1 q11EdgeS004G018082F00AtanH0 q11EdgeS004G018082F00AtanH1_exact hBridge33
theorem q11EdgeS004G018082F00AtanP0_exact : (q11EdgeS004G018082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c0f4b5eb1a8f62e : q11EdgeS004G018082F00AtanP1 = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanP1_exact : (q11EdgeS004G018082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G018082F00AtanP1 = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c0f4b5eb1a8f62e
  have hBridge2 : q11EdgeS004G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge10 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (108805233004282545481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00AtanP0 * (q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108805233004282545481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (108805233004282545481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F00AtanP0 * (q11EdgeS004G018082F00AtanDown ^ 2)) = q11EdgeS004G018082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00AtanDown ^ 2) 0 q11EdgeS004G018082F00AtanP0 q11EdgeS004G018082F00AtanP1 q11EdgeS004G018082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48b3ba65811e3e13 : q11EdgeS004G018082F00AtanP2 = N3.frac (11838578729116215717804944341796833521361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanP2_exact : (q11EdgeS004G018082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G018082F00AtanP2 = N3.frac (11838578729116215717804944341796833521361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48b3ba65811e3e13
  have hBridge2 : q11EdgeS004G018082F00AtanP1 = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c0f4b5eb1a8f62e
  have hBridge3 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge10 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108805233004282545481 : Int) * (108805233004282545481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (11838578729116215717804944341796833521361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00AtanP1 * (q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (11838578729116215717804944341796833521361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11838578729116215717804944341796833521361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (11838578729116215717804944341796833521361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F00AtanP1 * (q11EdgeS004G018082F00AtanDown ^ 2)) = q11EdgeS004G018082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00AtanDown ^ 2) 1 q11EdgeS004G018082F00AtanP1 q11EdgeS004G018082F00AtanP2 q11EdgeS004G018082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac8735d7df2c9166 : q11EdgeS004G018082F00AtanP3 = N3.frac (1288099317061032987091868590407342845584312630930013867519641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanP3_exact : (q11EdgeS004G018082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G018082F00AtanP3 = N3.frac (1288099317061032987091868590407342845584312630930013867519641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ac8735d7df2c9166
  have hBridge2 : q11EdgeS004G018082F00AtanP2 = N3.frac (11838578729116215717804944341796833521361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48b3ba65811e3e13
  have hBridge3 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge10 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11838578729116215717804944341796833521361 : Int) * (108805233004282545481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1288099317061032987091868590407342845584312630930013867519641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00AtanP2 * (q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (1288099317061032987091868590407342845584312630930013867519641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1288099317061032987091868590407342845584312630930013867519641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1288099317061032987091868590407342845584312630930013867519641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F00AtanP2 * (q11EdgeS004G018082F00AtanDown ^ 2)) = q11EdgeS004G018082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00AtanDown ^ 2) 2 q11EdgeS004G018082F00AtanP2 q11EdgeS004G018082F00AtanP3 q11EdgeS004G018082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c52f47ae1b002705 : q11EdgeS004G018082F00AtanP4 = N3.frac (140151946325482913290575667404714716388378963005757944410786222796966571243292321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanP4_exact : (q11EdgeS004G018082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G018082F00AtanP4 = N3.frac (140151946325482913290575667404714716388378963005757944410786222796966571243292321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c52f47ae1b002705
  have hBridge2 : q11EdgeS004G018082F00AtanP3 = N3.frac (1288099317061032987091868590407342845584312630930013867519641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ac8735d7df2c9166
  have hBridge3 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge10 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1288099317061032987091868590407342845584312630930013867519641 : Int) * (108805233004282545481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (140151946325482913290575667404714716388378963005757944410786222796966571243292321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00AtanP3 * (q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (140151946325482913290575667404714716388378963005757944410786222796966571243292321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140151946325482913290575667404714716388378963005757944410786222796966571243292321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (140151946325482913290575667404714716388378963005757944410786222796966571243292321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F00AtanP3 * (q11EdgeS004G018082F00AtanDown ^ 2)) = q11EdgeS004G018082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00AtanDown ^ 2) 3 q11EdgeS004G018082F00AtanP3 q11EdgeS004G018082F00AtanP4 q11EdgeS004G018082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_012482a3eb405164 : q11EdgeS004G018082F00AtanP5 = N3.frac (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanP5_exact : (q11EdgeS004G018082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G018082F00AtanP5 = N3.frac (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_012482a3eb405164
  have hBridge2 : q11EdgeS004G018082F00AtanP4 = N3.frac (140151946325482913290575667404714716388378963005757944410786222796966571243292321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c52f47ae1b002705
  have hBridge3 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge10 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140151946325482913290575667404714716388378963005757944410786222796966571243292321 : Int) * (108805233004282545481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00AtanP4 * (q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F00AtanP4 * (q11EdgeS004G018082F00AtanDown ^ 2)) = q11EdgeS004G018082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00AtanDown ^ 2) 4 q11EdgeS004G018082F00AtanP4 q11EdgeS004G018082F00AtanP5 q11EdgeS004G018082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_29debf6e57b9ec69 : q11EdgeS004G018082F00AtanP6 = N3.frac (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanP6_exact : (q11EdgeS004G018082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G018082F00AtanP6 = N3.frac (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_29debf6e57b9ec69
  have hBridge2 : q11EdgeS004G018082F00AtanP5 = N3.frac (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_012482a3eb405164
  have hBridge3 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10430974691 : Int) * (10430974691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (108805233004282545481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F00AtanDown ^ 2) = (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanDown) := pow_two q11EdgeS004G018082F00AtanDown
  have hBridge10 : (q11EdgeS004G018082F00AtanDown ^ 2) = N3.frac (108805233004282545481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15249265175947869302489433601555759679499111568903122452152417546430121223433729043701819080860551401 : Int) * (108805233004282545481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F00AtanP5 * (q11EdgeS004G018082F00AtanDown ^ 2)) = N3.frac (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F00AtanP5 * (q11EdgeS004G018082F00AtanDown ^ 2)) = q11EdgeS004G018082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F00AtanDown ^ 2) 5 q11EdgeS004G018082F00AtanP5 q11EdgeS004G018082F00AtanP6 q11EdgeS004G018082F00AtanP5_exact hBridge19
def q11EdgeS004G018082F00AtanSeries : QI := ⟨((87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309 : Rat) / (45045 * 2 ^ 494)), ((87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G018082F00AtanShifted : QI := ⟨((62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G018082F00AtanPositive : QI := ⟨((282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G018082F00AtanValue : QI := ⟨((1416048049285 : Rat) / 1099511627776), ((1416048049287 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a705d929c2a4bada : q11EdgeS004G018082F00AtanSeries.lo = N3.frac (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_013cea2a1a437f9f : q11EdgeS004G018082F00AtanSeries.hi = N3.frac (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanSeries_exact : atser q11EdgeS004G018082F00AtanRatio = q11EdgeS004G018082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082F00AtanRatio q11EdgeS004G018082F00AtanDown q11EdgeS004G018082F00AtanUp q11EdgeS004G018082F00AtanH0 q11EdgeS004G018082F00AtanP6 q11EdgeS004G018082F00AtanSeries
    q11EdgeS004G018082F00AtanDown_exact q11EdgeS004G018082F00AtanUp_exact q11EdgeS004G018082F00AtanH0_exact q11EdgeS004G018082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F00AtanDown = N3.frac (10430974691) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082F00AtanUp = N3.frac (41723898765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082F00AtanH0 = N3.frac (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b84ebbabe332d07a
  have hBridge7 : q11EdgeS004G018082F00AtanP6 = N3.frac (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_29debf6e57b9ec69
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (10430974691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10430974691 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10430974691 : Int) * (8528904591783027175102154066318192626732165326747408822219421522443869981003378467258263931864480478470171572524861773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (88964787938842443026855794405347802842306026558929966774400904349272696239940891577465323233876544312785930071434504122436387143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanH0) = N3.frac (88964787938842443026855794405347802842306026558929966774400904349272696239940891577465323233876544312785930071434504122436387143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10430974691 : Int) * (1659199850613099586978736520628258340340498330732460721426896029836872632420641371986541915235961812510500360993520768881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (17307071649056222624837753801830762167501402410198045277355553893916799287370256217179135110436984959339516437269778755180571390771 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanP6) = N3.frac (17307071649056222624837753801830762167501402410198045277355553893916799287370256217179135110436984959339516437269778755180571390771) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17307071649056222624837753801830762167501402410198045277355553893916799287370256217179135110436984959339516437269778755180571390771 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (17307071649056222624837753801830762167501402410198045277355553893916799287370256217179135110436984959339516437269778755180571390771 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanP6) / (13 : Rat)) = N3.frac (17307071649056222624837753801830762167501402410198045277355553893916799287370256217179135110436984959339516437269778755180571390771) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((88964787938842443026855794405347802842306026558929966774400904349272696239940891577465323233876544312785930071434504122436387143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (17307071649056222624837753801830762167501402410198045277355553893916799287370256217179135110436984959339516437269778755180571390771 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanH0) - ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanP6) / (13 : Rat))) = N3.frac (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((88964787938842443026855794405347802842306026558929966774400904349272696239940891577465323233876544312785930071434504122436387143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (17307071649056222624837753801830762167501402410198045277355553893916799287370256217179135110436984959339516437269778755180571390771 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87385861205343005996251580195170369397255504195894337406103707426336241752021341046820716521813529561417697683854036406128536121593191947097887626411339 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanH0) + ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanP6) / (13 : Rat))) = N3.frac (87385861205343005996251580195170369397255504195894337406103707426336241752021341046820716521813529561417697683854036406128536121593191947097887626411339) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41723898765 : Int) * 274877906944 - (10430974691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G018082F00AtanUp - q11EdgeS004G018082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((87385861205343005996251580195170369397255504195894337406103707426336241752021341046820716521813529561417697683854036406128536121593191947097887626411339 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanH0) + ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F00AtanUp - q11EdgeS004G018082F00AtanDown)) = N3.frac (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082F00AtanSeries.lo = N3.frac (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a705d929c2a4bada
  have hBridge52 : q11EdgeS004G018082F00AtanSeries.hi = N3.frac (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_013cea2a1a437f9f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanH0) - ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanP6) / (13 : Rat))) = q11EdgeS004G018082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanH0) + ((q11EdgeS004G018082F00AtanDown * q11EdgeS004G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F00AtanUp - q11EdgeS004G018082F00AtanDown)) = q11EdgeS004G018082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3acc5b0cd4a02f74 : q11EdgeS004G018082F00AtanShifted.lo = N3.frac (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84baed0153e8ef13 : q11EdgeS004G018082F00AtanShifted.hi = N3.frac (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanShifted_exact : atanS q11EdgeS004G018082F00AtanReduced = q11EdgeS004G018082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082F00AtanReduced q11EdgeS004G018082F00AtanRatio q11EdgeS004G018082F00AtanIndex q11EdgeS004G018082F00AtanSeries q11EdgeS004G018082F00AtanShifted
    q11EdgeS004G018082F00AtanIndex_exact q11EdgeS004G018082F00AtanRatio_exact q11EdgeS004G018082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082F00AtanSeries.lo = N3.frac (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a705d929c2a4bada
  have hBridge9 : q11EdgeS004G018082F00AtanSeries.hi = N3.frac (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_013cea2a1a437f9f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (87385861205343005876313573667210746607129870349207155585318988723663787979947352561977297460337653976366291368525730637905687211313625173696527888368309 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G018082F00AtanSeries.lo) = N3.frac (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (87385861207438394817748899387797204016539674707891763012001962915960544217435222437737069127012139217699392391737847464416808760634220179440988245900619 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G018082F00AtanSeries.hi) = N3.frac (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082F00AtanShifted.lo = N3.frac (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3acc5b0cd4a02f74
  have hBridge21 : q11EdgeS004G018082F00AtanShifted.hi = N3.frac (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84baed0153e8ef13
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G018082F00AtanSeries.lo) = q11EdgeS004G018082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G018082F00AtanSeries.hi) = q11EdgeS004G018082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9b6448e48eeeee2c : q11EdgeS004G018082F00AtanPositive.lo = N3.frac (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_825fede42f54a982 : q11EdgeS004G018082F00AtanPositive.hi = N3.frac (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F00AtanPositive_exact : atanP q11EdgeS004G018082F00AtanMagnitude = q11EdgeS004G018082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082F00AtanMagnitude q11EdgeS004G018082F00AtanReduced q11EdgeS004G018082F00AtanShifted q11EdgeS004G018082F00AtanPositive
    q11EdgeS004G018082F00AtanReduced_exact q11EdgeS004G018082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F00AtanMagnitude = N3.frac (3694555946146880658429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (3694555946146880658429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2620527975371880658428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082F00AtanShifted.lo = N3.frac (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3acc5b0cd4a02f74
  have hBridge24 : q11EdgeS004G018082F00AtanShifted.hi = N3.frac (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84baed0153e8ef13
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (62159850569667007059466962241830089007543816783135438389404991955890667058912202501262953279279071653683166381486051884778743500221158972406349120752634606883238374747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F00AtanShifted.hi) = N3.frac (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (62159850569467175197394672348824454617321214089781825246838746712587171255311990476514022824450832889136723950120776229964447790298890034632546474466911971107174027941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F00AtanShifted.lo) = N3.frac (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082F00AtanPositive.lo = N3.frac (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b6448e48eeeee2c
  have hBridge46 : q11EdgeS004G018082F00AtanPositive.hi = N3.frac (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_825fede42f54a982
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F00AtanShifted.hi) = q11EdgeS004G018082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F00AtanShifted.lo) = q11EdgeS004G018082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082F00AtanValue_exact : atanI q11EdgeS004G018082F00AtanArgument = q11EdgeS004G018082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082F00AtanArgument q11EdgeS004G018082F00AtanMagnitude q11EdgeS004G018082F00AtanPositive q11EdgeS004G018082F00AtanValue
    q11EdgeS004G018082F00AtanMagnitude_exact q11EdgeS004G018082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F00AtanArgument = N3.frac (3694555946146880658429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (3694555946146880658429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3694555946146880658429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F00AtanPositive.lo = N3.frac (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b6448e48eeeee2c
  have hBridge10 : q11EdgeS004G018082F00AtanPositive.hi = N3.frac (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_825fede42f54a982
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1416048049285 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19630788515435540687978568373450228975470531769022431945386681091939790669238824181793316792161620481902995987370709420054197786678976427656653512117645503177601056768 rfl
  have hInt13 : (282971501653200257240715032015521644094799158564084364912402982720489149982614556953473248896634490994116635832389198550249171969480907440267597676776451031393769558693 : Int) * 1099511627776 < ((1416048049285 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200086654373601756284809005401601608903350723444014482883442577105442818666911710753080415102361810519494510438197667655454324189060931090502473015882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G018082F00AtanPositive.lo) = N3.frac (1416048049285) 1099511627776 := root129_rdn_cert (1416048049285 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1416048049287 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19630802782920236966097512832201369541566916934600645270769976901327156268407332819462274535361161062671212630207869460213638335269957519017049121181535917718963748863 rfl
  have hInt17 : (282971501653400089103885909122972464969885699126313237244363334239857830360358915269209092398143482433337446923227091360070455211531018263418942932940873204760629538139 : Int) * 1099511627776 ≤ (1416048049287 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 200086640106117060006690060942850468337254338278436269558059281296055453067743202115411457359162269938726293795360507615294883640469949999142077406818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G018082F00AtanPositive.hi) = N3.frac (1416048049287) 1099511627776 := root129_rup_cert (1416048049287 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082F00AtanValue.lo = N3.frac (1416048049285) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082F00AtanValue.hi = N3.frac (1416048049287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1416048049285 : Int) * 1099511627776 = (1416048049285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082F00AtanPositive.lo) = q11EdgeS004G018082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1416048049287 : Int) * 1099511627776 = (1416048049287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082F00AtanPositive.hi) = q11EdgeS004G018082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082F00 : EV := ⟨⟨((1045381927555 : Rat) / 1099511627776), ((130672740945 : Rat) / 137438953472)⟩, ⟨((2182681890313 : Rat) / 2199023255552), ((2182681890315 : Rat) / 2199023255552)⟩, ⟨((1416048049285 : Rat) / 1099511627776), ((1416048049287 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082F00AtU_exact : edge q11EdgeS004G018082F00U q11EdgeS004G018082Y = q11EdgeS004G018082F00 := by
  refine q11Edge082_exact q11EdgeS004G018082F00U q11EdgeS004G018082Y q11EdgeS004G018082F00LogArgument q11EdgeS004G018082F00AtanArgument q11EdgeS004G018082F00LogValue q11EdgeS004G018082F00AtanValue q11EdgeS004G018082F00
    q11EdgeS004G018082F00LogArgument_exact q11EdgeS004G018082F00AtanArgument_exact q11EdgeS004G018082F00LogValue_exact q11EdgeS004G018082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F00U = N3.frac (3694555946146880658429) (1425974688813266605000) := rfl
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
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (3694555946146880658429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3694555946146880658429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082F00LogValue.lo = N3.frac (2182681890313) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082F00LogValue.hi = N3.frac (2182681890315) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2182681890313 : Int) * (2199023255552 : Int) = (2182681890313 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.lo) = N3.frac (2182681890313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2182681890315 : Int) * (2199023255552 : Int) = (2182681890315 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.hi) = N3.frac (2182681890315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082F00AtanValue.lo = N3.frac (1416048049285) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082F00AtanValue.hi = N3.frac (1416048049287) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2182681890313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-16341365239 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.lo) - (1 : Rat)) = N3.frac (-16341365239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3694555946146880658429 : Int) * (-16341365239 : Int) * (3135751502528899645134822440960000 : Int) = (-60374088111905391579933092949531 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.lo) - (1 : Rat))) = N3.frac (-60374088111905391579933092949531) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (1416048049285 : Int) * (4899611722701405695523160064 : Int) = (4752735040292080436393359375 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.lo) = N3.frac (4752735040292080436393359375) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-60374088111905391579933092949531 : Int) * 4899611722701405695523160064 + (4752735040292080436393359375 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (2981376337675026087711816907050469 : Int) * 3135751502528899645134822440960000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.lo)) = N3.frac (2981376337675026087711816907050469) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2182681890315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-16341365237 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.hi) - (1 : Rat)) = N3.frac (-16341365237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3694555946146880658429 : Int) * (-16341365237 : Int) * (3135751502528899645134822440960000 : Int) = (-60374088104516279687639331632673 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.hi) - (1 : Rat))) = N3.frac (-60374088104516279687639331632673) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (1416048049287 : Int) * (4899611722701405695523160064 : Int) = (4752735040298793111210703125 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.hi) = N3.frac (4752735040298793111210703125) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-60374088104516279687639331632673 : Int) * 4899611722701405695523160064 + (4752735040298793111210703125 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (2981376337686711311487210668367327 : Int) * 3135751502528899645134822440960000 * 4899611722701405695523160064 := rfl
  have hBridge77 : ((q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.hi)) = N3.frac (2981376337686711311487210668367327) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1045381927555 : Int) * 3135751502528899645134822440960000 ≤ (2981376337675026087711816907050469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2768800879088597478103876521426944 rfl
  have hInt80 : (2981376337675026087711816907050469 : Int) * 1099511627776 < ((1045381927555 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366950623440302167030945919533055 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.lo))) = N3.frac (1045381927555) 1099511627776 := root129_rdn_cert (1045381927555 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1045381927560 : Int)-1) * 3135751502528899645134822440960000 < (2981376337686711311487210668367327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3073834283183009618418347647434751 rfl
  have hInt84 : (2981376337686711311487210668367327 : Int) * 1099511627776 ≤ (1045381927560 : Int) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61917219345890026716474793525248 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.hi))) = N3.frac (1045381927560) 1099511627776 := root129_rup_cert (1045381927560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082F00.g.lo = N3.frac (1045381927555) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1045381927555 : Int) * 1099511627776 = (1045381927555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.lo))) = q11EdgeS004G018082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082F00.g.hi = N3.frac (130672740945) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1045381927560 : Int) * 137438953472 = (130672740945 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F00AtanValue.hi))) = q11EdgeS004G018082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082F00.l.lo = N3.frac (2182681890313) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2182681890313 : Int) * 2199023255552 = (2182681890313 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.lo) = q11EdgeS004G018082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082F00.l.hi = N3.frac (2182681890315) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2182681890315 : Int) * 2199023255552 = (2182681890315 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F00LogValue.hi) = q11EdgeS004G018082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082F00.a.lo = N3.frac (1416048049285) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1416048049285 : Int) * 1099511627776 = (1416048049285 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082F00AtanValue.lo = q11EdgeS004G018082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082F00.a.hi = N3.frac (1416048049287) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1416048049287 : Int) * 1099511627776 = (1416048049287 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082F00AtanValue.hi = q11EdgeS004G018082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082F00_exact : edge (q11EdgeS004G018082X + frequencyEdge 0) q11EdgeS004G018082Y = q11EdgeS004G018082F00 := by
  rw [q11EdgeS004G018082F00U_exact]
  exact q11EdgeS004G018082F00AtU_exact

end Li2Lean.P0.Q11Data
end
