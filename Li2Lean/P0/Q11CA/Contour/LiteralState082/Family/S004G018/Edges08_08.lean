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
def q11EdgeS004G018082P08U : Rat := ((1199100240723664099679 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082P08LogArgument : Rat := ((2591377469310613445833260375084217647903041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082P08AtanArgument : Rat := ((1199100240723664099679 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082P08U_exact : q11EdgeS004G018082X - pinnedEdge 8 = q11EdgeS004G018082P08U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (40 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (1199100240723664099679 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 8) = N3.frac (1199100240723664099679) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P08U = N3.frac (1199100240723664099679) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1199100240723664099679 : Int) * 1425974688813266605000 = (1199100240723664099679 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 8) = q11EdgeS004G018082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P08LogArgument_exact : q11EdgeS004G018082P08U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P08LogArgument := by
  have hBridge1 : q11EdgeS004G018082P08U = N3.frac (1199100240723664099679) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1199100240723664099679 : Int) * (1199100240723664099679 : Int) * (2033403813136092531312791050808226025000000 : Int) = (1437841387303549191732635375084217647903041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082P08U * q11EdgeS004G018082P08U) = N3.frac (1437841387303549191732635375084217647903041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08U ^ 2) = (q11EdgeS004G018082P08U * q11EdgeS004G018082P08U) := pow_two q11EdgeS004G018082P08U
  have hBridge8 : (q11EdgeS004G018082P08U ^ 2) = N3.frac (1437841387303549191732635375084217647903041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1437841387303549191732635375084217647903041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (2591377469310613445833260375084217647903041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P08U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P08LogArgument = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2591377469310613445833260375084217647903041 : Int) * 2033403813136092531312791050808226025000000 = (2591377469310613445833260375084217647903041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082P08U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P08AtanArgument_exact : q11EdgeS004G018082P08U / q11EdgeS004G018082Y = q11EdgeS004G018082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P08U = N3.frac (1199100240723664099679) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1199100240723664099679 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (1199100240723664099679 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P08U / q11EdgeS004G018082Y) = N3.frac (1199100240723664099679) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P08AtanArgument = N3.frac (1199100240723664099679) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1199100240723664099679 : Int) * 1074027970775000000000 = (1199100240723664099679 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P08U / q11EdgeS004G018082Y) = q11EdgeS004G018082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P08LogK : Int := 0
def q11EdgeS004G018082P08LogDown : Rat := ((350305438725 : Rat) / 274877906944)
def q11EdgeS004G018082P08LogUp : Rat := ((1401221754901 : Rat) / 1099511627776)
def q11EdgeS004G018082P08LogY : Rat := ((75427531781 : Rat) / 625183345669)
theorem q11EdgeS004G018082P08LogK_exact : logRed q11EdgeS004G018082P08LogArgument = q11EdgeS004G018082P08LogK := by
  have hBridge1 : q11EdgeS004G018082P08LogArgument = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (675108965793943012297781649524174028034561 : Int) * 2591377469310613445833260375084217647903041 + (-860361405829096268815511177381855719808413 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P08LogArgument.num = (2591377469310613445833260375084217647903041 : Int) ∧ q11EdgeS004G018082P08LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (675108965793943012297781649524174028034561) (-860361405829096268815511177381855719808413) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2591377469310613445833260375084217647903041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2591377469310613445833260375084217647903041 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2591377469310613445833260375084217647903041 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2591377469310613445833260375084217647903041 : Int) * 1 * (2033403813136092531312791050808226025000000 : Int) = (2591377469310613445833260375084217647903041 : Int) * 2033403813136092531312791050808226025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P08LogArgument / pow2z (0 : Int)) = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2591377469310613445833260375084217647903041 : Int) * 3 ≤ (4 : Int) * 2033403813136092531312791050808226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359482844612529787751383077980251156290877 rfl
  have hBridge42 : (q11EdgeS004G018082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt45 : (2 : Int) * 2033403813136092531312791050808226025000000 ≤ (2591377469310613445833260375084217647903041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3707324781659655274874199023636200893709123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2591377469310613445833260375084217647903041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G018082P08LogDown_exact : rdn (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK) = q11EdgeS004G018082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogArgument = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2591377469310613445833260375084217647903041 : Int) * 1 * (2033403813136092531312791050808226025000000 : Int) = (2591377469310613445833260375084217647903041 : Int) * 2033403813136092531312791050808226025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK) = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2033403813136092531312791050808226025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1401221754900 : Int) * 2033403813136092531312791050808226025000000 ≤ (2591377469310613445833260375084217647903041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 856825126348242659570925026987370430466816 rfl
  have hInt18 : (2591377469310613445833260375084217647903041 : Int) * 1099511627776 < ((1401221754900 : Int)+1) * 2033403813136092531312791050808226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176578686787849871741866023820855594533183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK)) = N3.frac (1401221754900) 1099511627776 := root129_rdn_cert (1401221754900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P08LogDown = N3.frac (350305438725) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1401221754900 : Int) * 274877906944 = (350305438725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK)) = q11EdgeS004G018082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P08LogUp_exact : rup (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK) = q11EdgeS004G018082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogArgument = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2591377469310613445833260375084217647903041 : Int) * 1 * (2033403813136092531312791050808226025000000 : Int) = (2591377469310613445833260375084217647903041 : Int) * 2033403813136092531312791050808226025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK) = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2033403813136092531312791050808226025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1401221754901 : Int)-1) * 2033403813136092531312791050808226025000000 < (2591377469310613445833260375084217647903041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856825126348242659570925026987370430466815 rfl
  have hInt18 : (2591377469310613445833260375084217647903041 : Int) * 1099511627776 ≤ (1401221754901 : Int) * 2033403813136092531312791050808226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176578686787849871741866023820855594533184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK)) = N3.frac (1401221754901) 1099511627776 := root129_rup_cert (1401221754901 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P08LogUp = N3.frac (1401221754901) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1401221754901 : Int) * 1099511627776 = (1401221754901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P08LogArgument / pow2z q11EdgeS004G018082P08LogK)) = q11EdgeS004G018082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P08LogY_exact : logCoordinate q11EdgeS004G018082P08LogDown = q11EdgeS004G018082P08LogY := by
  have hBridge1 : q11EdgeS004G018082P08LogDown = N3.frac (350305438725) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((350305438725 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (75427531781 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P08LogDown - (1 : Rat)) = N3.frac (75427531781) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((350305438725 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (625183345669 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P08LogDown + (1 : Rat)) = N3.frac (625183345669) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75427531781 : Int) * 274877906944 * (625183345669 : Int) = (75427531781 : Int) * 274877906944 * (625183345669 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P08LogDown - (1 : Rat)) / (q11EdgeS004G018082P08LogDown + (1 : Rat))) = N3.frac (75427531781) (625183345669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P08LogDown = ((q11EdgeS004G018082P08LogDown - (1 : Rat)) / (q11EdgeS004G018082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P08LogDown = N3.frac (75427531781) (625183345669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt23 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75427531781 : Int) * 625183345669 = (75427531781 : Int) * 625183345669 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P08LogDown = q11EdgeS004G018082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P08LogH0 : Rat := ((4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044 : Rat) / 4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495)
def q11EdgeS004G018082P08LogH1 : Rat := ((3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909 : Rat) / 11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295)
def q11EdgeS004G018082P08LogH2 : Rat := ((5973418337742402115809728750092056394453007770604809667451191878655046304 : Rat) / 29556268324556592504693995113651751347339858316975017376751860778705493095)
def q11EdgeS004G018082P08LogH3 : Rat := ((15297198244933838865889588214514776728948095899519 : Rat) / 105867543426831046325156198772598370804785281223653)
def q11EdgeS004G018082P08LogH4 : Rat := ((4350600185675891636920820 : Rat) / 38694567354486549764698539)
def q11EdgeS004G018082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P08LogP1 : Rat := ((5689312550573765031961 : Rat) / 390854215701884341057561)
def q11EdgeS004G018082P08LogP2 : Rat := ((32368277298116159694502943133001207351505521 : Rat) / 152767017931935131782332177161036610107915268721)
def q11EdgeS004G018082P08LogP3 : Rat := ((184153246272624144366215889470727149312787625229476703418032956681 : Rat) / 59709632978902207080189889118488386560282542054494984599498708643849481)
def q11EdgeS004G018082P08LogP4 : Rat := ((1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441 : Rat) / 23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841)
def q11EdgeS004G018082P08LogP5 : Rat := ((5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801 : Rat) / 9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801)
def q11EdgeS004G018082P08LogP6 : Rat := ((33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761 : Rat) / 3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361)
theorem q11EdgeS004G018082P08LogH6_exact : hsum (q11EdgeS004G018082P08LogY ^ 2) 6 0 = q11EdgeS004G018082P08LogH6 := by
  have hBridge1 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt2 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge6 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge8 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P08LogH5_exact : hsum (q11EdgeS004G018082P08LogY ^ 2) 5 1 = q11EdgeS004G018082P08LogH5 := by
  have hBridge1 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt2 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge6 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge8 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5689312550573765031961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 390854215701884341057561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH6)) = q11EdgeS004G018082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 5 0 q11EdgeS004G018082P08LogH6 q11EdgeS004G018082P08LogH5 q11EdgeS004G018082P08LogH6_exact hBridge32
theorem q11EdgeS004G018082P08LogH4_exact : hsum (q11EdgeS004G018082P08LogY ^ 2) 4 2 = q11EdgeS004G018082P08LogH4 := by
  have hBridge1 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt2 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge6 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge8 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogH4 = N3.frac (4350600185675891636920820) (38694567354486549764698539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4299396372720727751633171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5689312550573765031961 : Int) * (1 : Int) * (4299396372720727751633171 : Int) = (5689312550573765031961 : Int) * 390854215701884341057561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH5) = N3.frac (5689312550573765031961) (4299396372720727751633171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4299396372720727751633171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38694567354486549764698539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4299396372720727751633171 + (5689312550573765031961 : Int) * 9) * (38694567354486549764698539 : Int) = (4350600185675891636920820 : Int) * 9 * 4299396372720727751633171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH5)) = N3.frac (4350600185675891636920820) (38694567354486549764698539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38694567354486549764698539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38694567354486549764698539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4350600185675891636920820 : Int) * 38694567354486549764698539 = (4350600185675891636920820 : Int) * 38694567354486549764698539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH5)) = q11EdgeS004G018082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 4 1 q11EdgeS004G018082P08LogH5 q11EdgeS004G018082P08LogH4 q11EdgeS004G018082P08LogH5_exact hBridge32
theorem q11EdgeS004G018082P08LogH3_exact : hsum (q11EdgeS004G018082P08LogY ^ 2) 3 3 = q11EdgeS004G018082P08LogH3 := by
  have hBridge1 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt2 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge6 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge8 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogH3 = N3.frac (15297198244933838865889588214514776728948095899519) (105867543426831046325156198772598370804785281223653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P08LogH4 = N3.frac (4350600185675891636920820) (38694567354486549764698539) := rfl
  have hInt19 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38694567354486549764698539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15123934775261578046450885538942624400683611603379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5689312550573765031961 : Int) * (4350600185675891636920820 : Int) * (15123934775261578046450885538942624400683611603379 : Int) = (24751924238894402776957525081736046894926328020 : Int) * 390854215701884341057561 * 38694567354486549764698539 := rfl
  have hBridge23 : ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH4) = N3.frac (24751924238894402776957525081736046894926328020) (15123934775261578046450885538942624400683611603379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15123934775261578046450885538942624400683611603379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105867543426831046325156198772598370804785281223653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15123934775261578046450885538942624400683611603379 + (24751924238894402776957525081736046894926328020 : Int) * 7) * (105867543426831046325156198772598370804785281223653 : Int) = (15297198244933838865889588214514776728948095899519 : Int) * 7 * 15123934775261578046450885538942624400683611603379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH4)) = N3.frac (15297198244933838865889588214514776728948095899519) (105867543426831046325156198772598370804785281223653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105867543426831046325156198772598370804785281223653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105867543426831046325156198772598370804785281223653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15297198244933838865889588214514776728948095899519 : Int) * 105867543426831046325156198772598370804785281223653 = (15297198244933838865889588214514776728948095899519 : Int) * 105867543426831046325156198772598370804785281223653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH4)) = q11EdgeS004G018082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 3 2 q11EdgeS004G018082P08LogH4 q11EdgeS004G018082P08LogH3 q11EdgeS004G018082P08LogH4_exact hBridge32
theorem q11EdgeS004G018082P08LogH2_exact : hsum (q11EdgeS004G018082P08LogY ^ 2) 2 4 = q11EdgeS004G018082P08LogH2 := by
  have hBridge1 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt2 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge6 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge8 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogH2 = N3.frac (5973418337742402115809728750092056394453007770604809667451191878655046304) (29556268324556592504693995113651751347339858316975017376751860778705493095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P08LogH3 = N3.frac (15297198244933838865889588214514776728948095899519) (105867543426831046325156198772598370804785281223653) := rfl
  have hInt19 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105867543426831046325156198772598370804785281223653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5911253664911318500938799022730350269467971663395003475350372155741098619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5689312550573765031961 : Int) * (15297198244933838865889588214514776728948095899519 : Int) * (5911253664911318500938799022730350269467971663395003475350372155741098619 : Int) = (12432934566216722974185945472341224997007221441961238420163944582789537 : Int) * 390854215701884341057561 * 105867543426831046325156198772598370804785281223653 := rfl
  have hBridge23 : ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH3) = N3.frac (12432934566216722974185945472341224997007221441961238420163944582789537) (5911253664911318500938799022730350269467971663395003475350372155741098619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5911253664911318500938799022730350269467971663395003475350372155741098619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29556268324556592504693995113651751347339858316975017376751860778705493095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5911253664911318500938799022730350269467971663395003475350372155741098619 + (12432934566216722974185945472341224997007221441961238420163944582789537 : Int) * 5) * (29556268324556592504693995113651751347339858316975017376751860778705493095 : Int) = (5973418337742402115809728750092056394453007770604809667451191878655046304 : Int) * 5 * 5911253664911318500938799022730350269467971663395003475350372155741098619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH3)) = N3.frac (5973418337742402115809728750092056394453007770604809667451191878655046304) (29556268324556592504693995113651751347339858316975017376751860778705493095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29556268324556592504693995113651751347339858316975017376751860778705493095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29556268324556592504693995113651751347339858316975017376751860778705493095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5973418337742402115809728750092056394453007770604809667451191878655046304 : Int) * 29556268324556592504693995113651751347339858316975017376751860778705493095 = (5973418337742402115809728750092056394453007770604809667451191878655046304 : Int) * 29556268324556592504693995113651751347339858316975017376751860778705493095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH3)) = q11EdgeS004G018082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 2 3 q11EdgeS004G018082P08LogH3 q11EdgeS004G018082P08LogH2 q11EdgeS004G018082P08LogH3_exact hBridge32
theorem q11EdgeS004G018082P08LogH1_exact : hsum (q11EdgeS004G018082P08LogY ^ 2) 1 5 = q11EdgeS004G018082P08LogH1 := by
  have hBridge1 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt2 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge6 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge8 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogH1 = N3.frac (3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909) (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P08LogH2 = N3.frac (5973418337742402115809728750092056394453007770604809667451191878655046304) (29556268324556592504693995113651751347339858316975017376751860778705493095) := rfl
  have hInt19 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29556268324556592504693995113651751347339858316975017376751860778705493095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5689312550573765031961 : Int) * (5973418337742402115809728750092056394453007770604809667451191878655046304 : Int) * (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) = (33984643918745325588094036032557033139960556813405009158005042442835686947842371476308494922144 : Int) * 390854215701884341057561 * 29556268324556592504693995113651751347339858316975017376751860778705493095 := rfl
  have hBridge23 : ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH2) = N3.frac (33984643918745325588094036032557033139960556813405009158005042442835686947842371476308494922144) (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 + (33984643918745325588094036032557033139960556813405009158005042442835686947842371476308494922144 : Int) * 3) * (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) = (3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909 : Int) * 3 * 11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH2)) = N3.frac (3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909) (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909 : Int) * 11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 = (3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909 : Int) * 11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH2)) = q11EdgeS004G018082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 1 4 q11EdgeS004G018082P08LogH2 q11EdgeS004G018082P08LogH1 q11EdgeS004G018082P08LogH2_exact hBridge32
theorem q11EdgeS004G018082P08LogH0_exact : hsum (q11EdgeS004G018082P08LogY ^ 2) 0 6 = q11EdgeS004G018082P08LogH0 := by
  have hBridge1 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt2 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge6 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge8 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P08LogH0 = N3.frac (4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044) (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P08LogH1 = N3.frac (3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909) (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295) := rfl
  have hInt19 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5689312550573765031961 : Int) * (3884715335608416693454401263950116114608321660597704545341110563769052926362112750592039255935909 : Int) * (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) = (22101359714283340798394378009227728665504819927683265787590634904209725391834379297375167070691756094712183486352587549 : Int) * 390854215701884341057561 * 11552192075069014103598921683752677244405083311352898608549316563978651718242811137347192283041295 := rfl
  have hBridge23 : ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH1) = N3.frac (22101359714283340798394378009227728665504819927683265787590634904209725391834379297375167070691756094712183486352587549) (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 + (22101359714283340798394378009227728665504819927683265787590634904209725391834379297375167070691756094712183486352587549 : Int) * 1) * (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) = (4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044 : Int) * 1 * 4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH1)) = N3.frac (4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044) (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044 : Int) * 4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 = (4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044 : Int) * 4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P08LogY ^ 2) * q11EdgeS004G018082P08LogH1)) = q11EdgeS004G018082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 0 5 q11EdgeS004G018082P08LogH1 q11EdgeS004G018082P08LogH0 q11EdgeS004G018082P08LogH1_exact hBridge32
theorem q11EdgeS004G018082P08LogP0_exact : (q11EdgeS004G018082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P08LogP0 := by
  have hBridge1 : q11EdgeS004G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P08LogP1_exact : (q11EdgeS004G018082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P08LogP1 := by
  have hBridge1 : q11EdgeS004G018082P08LogP1 = N3.frac (5689312550573765031961) (390854215701884341057561) := rfl
  have hBridge2 : q11EdgeS004G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt4 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge8 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge10 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5689312550573765031961 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 1 * 390854215701884341057561 := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogP0 * (q11EdgeS004G018082P08LogY ^ 2)) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5689312550573765031961 : Int) * 390854215701884341057561 = (5689312550573765031961 : Int) * 390854215701884341057561 := rfl
  have hBridge19 : (q11EdgeS004G018082P08LogP0 * (q11EdgeS004G018082P08LogY ^ 2)) = q11EdgeS004G018082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 0 q11EdgeS004G018082P08LogP0 q11EdgeS004G018082P08LogP1 q11EdgeS004G018082P08LogP0_exact hBridge19
theorem q11EdgeS004G018082P08LogP2_exact : (q11EdgeS004G018082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P08LogP2 := by
  have hBridge1 : q11EdgeS004G018082P08LogP2 = N3.frac (32368277298116159694502943133001207351505521) (152767017931935131782332177161036610107915268721) := rfl
  have hBridge2 : q11EdgeS004G018082P08LogP1 = N3.frac (5689312550573765031961) (390854215701884341057561) := rfl
  have hBridge3 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt4 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge8 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge10 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge9.trans hBridge8
  have hInt11 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152767017931935131782332177161036610107915268721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5689312550573765031961 : Int) * (5689312550573765031961 : Int) * (152767017931935131782332177161036610107915268721 : Int) = (32368277298116159694502943133001207351505521 : Int) * 390854215701884341057561 * 390854215701884341057561 := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogP1 * (q11EdgeS004G018082P08LogY ^ 2)) = N3.frac (32368277298116159694502943133001207351505521) (152767017931935131782332177161036610107915268721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152767017931935131782332177161036610107915268721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152767017931935131782332177161036610107915268721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32368277298116159694502943133001207351505521 : Int) * 152767017931935131782332177161036610107915268721 = (32368277298116159694502943133001207351505521 : Int) * 152767017931935131782332177161036610107915268721 := rfl
  have hBridge19 : (q11EdgeS004G018082P08LogP1 * (q11EdgeS004G018082P08LogY ^ 2)) = q11EdgeS004G018082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 1 q11EdgeS004G018082P08LogP1 q11EdgeS004G018082P08LogP2 q11EdgeS004G018082P08LogP1_exact hBridge19
theorem q11EdgeS004G018082P08LogP3_exact : (q11EdgeS004G018082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P08LogP3 := by
  have hBridge1 : q11EdgeS004G018082P08LogP3 = N3.frac (184153246272624144366215889470727149312787625229476703418032956681) (59709632978902207080189889118488386560282542054494984599498708643849481) := rfl
  have hBridge2 : q11EdgeS004G018082P08LogP2 = N3.frac (32368277298116159694502943133001207351505521) (152767017931935131782332177161036610107915268721) := rfl
  have hBridge3 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt4 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge8 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge10 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge9.trans hBridge8
  have hInt11 : (152767017931935131782332177161036610107915268721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59709632978902207080189889118488386560282542054494984599498708643849481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32368277298116159694502943133001207351505521 : Int) * (5689312550573765031961 : Int) * (59709632978902207080189889118488386560282542054494984599498708643849481 : Int) = (184153246272624144366215889470727149312787625229476703418032956681 : Int) * 152767017931935131782332177161036610107915268721 * 390854215701884341057561 := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogP2 * (q11EdgeS004G018082P08LogY ^ 2)) = N3.frac (184153246272624144366215889470727149312787625229476703418032956681) (59709632978902207080189889118488386560282542054494984599498708643849481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59709632978902207080189889118488386560282542054494984599498708643849481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59709632978902207080189889118488386560282542054494984599498708643849481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184153246272624144366215889470727149312787625229476703418032956681 : Int) * 59709632978902207080189889118488386560282542054494984599498708643849481 = (184153246272624144366215889470727149312787625229476703418032956681 : Int) * 59709632978902207080189889118488386560282542054494984599498708643849481 := rfl
  have hBridge19 : (q11EdgeS004G018082P08LogP2 * (q11EdgeS004G018082P08LogY ^ 2)) = q11EdgeS004G018082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 2 q11EdgeS004G018082P08LogP2 q11EdgeS004G018082P08LogP3 q11EdgeS004G018082P08LogP2_exact hBridge19
theorem q11EdgeS004G018082P08LogP4_exact : (q11EdgeS004G018082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P08LogP4 := by
  have hBridge1 : q11EdgeS004G018082P08LogP4 = N3.frac (1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441) (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841) := rfl
  have hBridge2 : q11EdgeS004G018082P08LogP3 = N3.frac (184153246272624144366215889470727149312787625229476703418032956681) (59709632978902207080189889118488386560282542054494984599498708643849481) := rfl
  have hBridge3 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt4 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge8 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge10 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge9.trans hBridge8
  have hInt11 : (59709632978902207080189889118488386560282542054494984599498708643849481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184153246272624144366215889470727149312787625229476703418032956681 : Int) * (5689312550573765031961 : Int) * (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 : Int) = (1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441 : Int) * 59709632978902207080189889118488386560282542054494984599498708643849481 * 390854215701884341057561 := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogP3 * (q11EdgeS004G018082P08LogY ^ 2)) = N3.frac (1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441) (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441 : Int) * 23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 = (1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441 : Int) * 23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 := rfl
  have hBridge19 : (q11EdgeS004G018082P08LogP3 * (q11EdgeS004G018082P08LogY ^ 2)) = q11EdgeS004G018082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 3 q11EdgeS004G018082P08LogP3 q11EdgeS004G018082P08LogP4 q11EdgeS004G018082P08LogP3_exact hBridge19
theorem q11EdgeS004G018082P08LogP5_exact : (q11EdgeS004G018082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P08LogP5 := by
  have hBridge1 : q11EdgeS004G018082P08LogP5 = N3.frac (5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801) (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801) := rfl
  have hBridge2 : q11EdgeS004G018082P08LogP4 = N3.frac (1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441) (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841) := rfl
  have hBridge3 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt4 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge8 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge10 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge9.trans hBridge8
  have hInt11 : (23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1047705375247741959209057952286842966121764317902120449664638787454772243883825293481441 : Int) * (5689312550573765031961 : Int) * (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 : Int) = (5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801 : Int) * 23337761767816190108280649866167024736171885477480603249594578917128589329783456843125640975841 * 390854215701884341057561 := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogP4 * (q11EdgeS004G018082P08LogY ^ 2)) = N3.frac (5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801) (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801 : Int) * 9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 = (5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801 : Int) * 9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 := rfl
  have hBridge19 : (q11EdgeS004G018082P08LogP4 * (q11EdgeS004G018082P08LogY ^ 2)) = q11EdgeS004G018082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 4 q11EdgeS004G018082P08LogP4 q11EdgeS004G018082P08LogP5 q11EdgeS004G018082P08LogP4_exact hBridge19
theorem q11EdgeS004G018082P08LogP6_exact : (q11EdgeS004G018082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P08LogP6 := by
  have hBridge1 : q11EdgeS004G018082P08LogP6 = N3.frac (33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761) (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361) := rfl
  have hBridge2 : q11EdgeS004G018082P08LogP5 = N3.frac (5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801) (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801) := rfl
  have hBridge3 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hInt4 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge8 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge10 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge9.trans hBridge8
  have hInt11 : (9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5960723340700574395804413645141502781310340229479365689967492248954721450135415666565374179669869200325335801 : Int) * (5689312550573765031961 : Int) * (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 : Int) = (33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761 : Int) * 9121662571997218789224804911529117805331167243195724172774471663003255380621096235449782559435014475692912225991383801 * 390854215701884341057561 := rfl
  have hBridge15 : (q11EdgeS004G018082P08LogP5 * (q11EdgeS004G018082P08LogY ^ 2)) = N3.frac (33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761) (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761 : Int) * 3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 = (33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761 : Int) * 3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 := rfl
  have hBridge19 : (q11EdgeS004G018082P08LogP5 * (q11EdgeS004G018082P08LogY ^ 2)) = q11EdgeS004G018082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08LogY ^ 2) 5 q11EdgeS004G018082P08LogP5 q11EdgeS004G018082P08LogP6 q11EdgeS004G018082P08LogP5_exact hBridge19
def q11EdgeS004G018082P08LogPositive : QI := ⟨((266607855089 : Rat) / 1099511627776), ((33325981887 : Rat) / 137438953472)⟩
theorem q11EdgeS004G018082P08LogPositive_exact : logPos q11EdgeS004G018082P08LogArgument q11EdgeS004G018082P08LogK = q11EdgeS004G018082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P08LogArgument q11EdgeS004G018082P08LogK q11EdgeS004G018082P08LogDown q11EdgeS004G018082P08LogUp q11EdgeS004G018082P08LogY q11EdgeS004G018082P08LogH0 q11EdgeS004G018082P08LogP6 q11EdgeS004G018082P08LogPositive
    q11EdgeS004G018082P08LogDown_exact q11EdgeS004G018082P08LogUp_exact q11EdgeS004G018082P08LogY_exact q11EdgeS004G018082P08LogH0_exact q11EdgeS004G018082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P08LogDown = N3.frac (350305438725) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082P08LogUp = N3.frac (1401221754901) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P08LogY = N3.frac (75427531781) (625183345669) := rfl
  have hBridge7 : q11EdgeS004G018082P08LogH0 = N3.frac (4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044) (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495) := rfl
  have hBridge8 : q11EdgeS004G018082P08LogP6 = N3.frac (33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761) (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (350305438725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350305438724 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (625183345669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625183345668 rfl
  have hInt15 : (0 : Int) * 625183345669 ≤ (75427531781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75427531781 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G018082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75427531781 : Int) * (4537324332852906641464672809216141042304432605309566731310954108090821138799277015845017533991023921562703735352087569044 : Int) * (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 : Int) = (342239175316967238097302580705917028166596055814159973969297278781452920681169079292472900615610204612402087182556998338761341787364 : Int) * 625183345669 * 4515222973138623300666278431206913313638927785381883465523363473186611413407442636547642366920332165467991551865734981495 := rfl
  have hBridge21 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0) = N3.frac (342239175316967238097302580705917028166596055814159973969297278781452920681169079292472900615610204612402087182556998338761341787364) (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (342239175316967238097302580705917028166596055814159973969297278781452920681169079292472900615610204612402087182556998338761341787364 : Int) * (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 : Int) = (684478350633934476194605161411834056333192111628319947938594557562905841362338158584945801231220409224804174365113996677522683574728 : Int) * 1 * 2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) = N3.frac (684478350633934476194605161411834056333192111628319947938594557562905841362338158584945801231220409224804174365113996677522683574728) (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2228928840409539802440575610918285320277131710142980817597482467511671325924306623281318649872758815406934932231121547156867706235818605803124860568047509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75427531781 : Int) * (33912418112745758320346461657034575958978302968032932941198475073500026135282145072935797753546643733563603713746958357458822535761 : Int) * (2228928840409539802440575610918285320277131710142980817597482467511671325924306623281318649872758815406934932231121547156867706235818605803124860568047509 : Int) = (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341 : Int) * 625183345669 * 3565240270475206055741396565238459796353983336491739020150175406594051188156470128622252619068845817141653190654583996649736426483250183969361 := rfl
  have hBridge31 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) = N3.frac (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341) (2228928840409539802440575610918285320277131710142980817597482467511671325924306623281318649872758815406934932231121547156867706235818605803124860568047509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (625183345669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (75427531781 : Int) * (75427531781 : Int) * (390854215701884341057561 : Int) = (5689312550573765031961 : Int) * 625183345669 * 625183345669 := rfl
  have hBridge36 : (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) = N3.frac (5689312550573765031961) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G018082P08LogY ^ 2) = (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogY) := pow_two q11EdgeS004G018082P08LogY
  have hBridge38 : (q11EdgeS004G018082P08LogY ^ 2) = N3.frac (5689312550573765031961) (390854215701884341057561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 390854215701884341057561 - (5689312550573765031961 : Int) * 1) * (390854215701884341057561 : Int) = (385164903151310576025600 : Int) * 1 * 390854215701884341057561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2)) = N3.frac (385164903151310576025600) (390854215701884341057561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2228928840409539802440575610918285320277131710142980817597482467511671325924306623281318649872758815406934932231121547156867706235818605803124860568047509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (390854215701884341057561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2196484332159051750083827574238414794182040996893383464016324110940046910931472040993478868100594318013331434768549844372129671898479600391152013305446400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (385164903151310576025600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341 : Int) * 390854215701884341057561 * (2196484332159051750083827574238414794182040996893383464016324110940046910931472040993478868100594318013331434768549844372129671898479600391152013305446400 : Int) = (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341 : Int) * 2228928840409539802440575610918285320277131710142980817597482467511671325924306623281318649872758815406934932231121547156867706235818605803124860568047509 * (385164903151310576025600 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))) = N3.frac (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341) (2196484332159051750083827574238414794182040996893383464016324110940046910931472040993478868100594318013331434768549844372129671898479600391152013305446400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2196484332159051750083827574238414794182040996893383464016324110940046910931472040993478868100594318013331434768549844372129671898479600391152013305446400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341 : Int) * (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 : Int) = (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341 : Int) * 1 * 2196484332159051750083827574238414794182040996893383464016324110940046910931472040993478868100594318013331434768549844372129671898479600391152013305446400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2)))) = N3.frac (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341) (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G018082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G018082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G018082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G018082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1401221754901 : Int) * 274877906944 - (350305438725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G018082P08LogUp - q11EdgeS004G018082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1401221754900 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (350305438725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1401221754900 : Int) = (1 : Int) * 1099511627776 * (350305438725 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G018082P08LogUp - q11EdgeS004G018082P08LogDown) / q11EdgeS004G018082P08LogDown) = N3.frac (1) (1401221754900) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((684478350633934476194605161411834056333192111628319947938594557562905841362338158584945801231220409224804174365113996677522683574728 : Int) * 1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 - (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341 : Int) * 2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155) * (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 : Int) = (29588893112071360701268703570636257674482463198839915310615520408854788967899889621950457514675850750841317758775738946962588525390173892797262750245331 : Int) * 2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 * 1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) = N3.frac (29588893112071360701268703570636257674482463198839915310615520408854788967899889621950457514675850750841317758775738946962588525390173892797262750245331) (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G018082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((29588893112071360701268703570636257674482463198839915310615520408854788967899889621950457514675850750841317758775738946962588525390173892797262750245331 : Int) * 1 + (0 : Int) * 122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800) * (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 : Int) = (29588893112071360701268703570636257674482463198839915310615520408854788967899889621950457514675850750841317758775738946962588525390173892797262750245331 : Int) * 122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) + ((q11EdgeS004G018082P08LogK : Rat) * L2.lo)) = N3.frac (29588893112071360701268703570636257674482463198839915310615520408854788967899889621950457514675850750841317758775738946962588525390173892797262750245331) (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((684478350633934476194605161411834056333192111628319947938594557562905841362338158584945801231220409224804174365113996677522683574728 : Int) * 1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 + (2557929994969690726880877915566873400361694499410750676476889782835159532223324602890717448028227875679253215503538328099308895214951836520341 : Int) * 2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155) * (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 : Int) = (266300038013758106301357713589488074901475915590282626794361185032646880276769325662000766837864091653628315580340156953670373384710182825605268425248661 : Int) * 2822842204788333832835223666469030723023244001902930695796568590252753696211085870982053430665343355188074667525247534812733903395155 * 1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) = N3.frac (266300038013758106301357713589488074901475915590282626794361185032646880276769325662000766837864091653628315580340156953670373384710182825605268425248661) (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1401221754900 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((266300038013758106301357713589488074901475915590282626794361185032646880276769325662000766837864091653628315580340156953670373384710182825605268425248661 : Int) * 1401221754900 + (1 : Int) * 1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200) * (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 : Int) = (88766679338180627001760787835727973607790658974586148427448368055569179066298869394386404739700487814781311997080791822293669488723199012697947152439943 : Int) * 1098242166079525875041913787119207397091020498446691732008162055470023455465736020496739434050297159006665717384274922186064835949239800195576006652723200 * 1401221754900 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) + ((q11EdgeS004G018082P08LogUp - q11EdgeS004G018082P08LogDown) / q11EdgeS004G018082P08LogDown)) = N3.frac (88766679338180627001760787835727973607790658974586148427448368055569179066298869394386404739700487814781311997080791822293669488723199012697947152439943) (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G018082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((88766679338180627001760787835727973607790658974586148427448368055569179066298869394386404739700487814781311997080791822293669488723199012697947152439943 : Int) * 1 + (0 : Int) * 366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400) * (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 : Int) = (88766679338180627001760787835727973607790658974586148427448368055569179066298869394386404739700487814781311997080791822293669488723199012697947152439943 : Int) * 366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) + ((q11EdgeS004G018082P08LogUp - q11EdgeS004G018082P08LogDown) / q11EdgeS004G018082P08LogDown)) + ((q11EdgeS004G018082P08LogK : Rat) * L2.hi)) = N3.frac (88766679338180627001760787835727973607790658974586148427448368055569179066298869394386404739700487814781311997080791822293669488723199012697947152439943) (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (266607855089 : Int) * 122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 ≤ (29588893112071360701268703570636257674482463198839915310615520408854788967899889621950457514675850750841317758775738946962588525390173892797262750245331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103688894945358824925623905877443984233142473718356358342567706748575321850116709736565256295444116489369218343284187424751556801501128417800336395206656 rfl
  have hInt114 : (29588893112071360701268703570636257674482463198839915310615520408854788967899889621950457514675850750841317758775738946962588525390173892797262750245331 : Int) * 1099511627776 < ((266607855089 : Int)+1) * 122026907342169541671323754124356377454557833160743525778684672830002606162859557832971048227810795445185079709363880242896092883248866688397334072524800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18338012396810716745699848246912393221415359442387167436116966081427284312742848096405791932366678955815861366079692818144536081747738270596997677318143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) + ((q11EdgeS004G018082P08LogK : Rat) * L2.lo))) = N3.frac (266607855089) 1099511627776 := root129_rdn_cert (266607855089 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((266607855096 : Int)-1) * 366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 < (88766679338180627001760787835727973607790658974586148427448368055569179066298869394386404739700487814781311997080791822293669488723199012697947152439943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276821334521759582176003279808235652344831783617216918297172920342248814824670874321133624551684307544888481438177061769566413695889086416871440429088767 rfl
  have hInt118 : (88766679338180627001760787835727973607790658974586148427448368055569179066298869394386404739700487814781311997080791822293669488723199012697947152439943 : Int) * 1099511627776 ≤ (266607855096 : Int) * 366080722026508625013971262373069132363673499482230577336054018490007818488578673498913144683432386335555239128091640728688278649746600065192002217574400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89259387504749042837967982564833480018841715865013659038881098147759003663907799177779520131748078790666757689914578959121864953857513648320561788485632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) + ((q11EdgeS004G018082P08LogUp - q11EdgeS004G018082P08LogDown) / q11EdgeS004G018082P08LogDown)) + ((q11EdgeS004G018082P08LogK : Rat) * L2.hi))) = N3.frac (266607855096) 1099511627776 := root129_rup_cert (266607855096 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G018082P08LogPositive.lo = N3.frac (266607855089) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G018082P08LogPositive.hi = N3.frac (33325981887) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (266607855089 : Int) * 1099511627776 = (266607855089 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) + ((q11EdgeS004G018082P08LogK : Rat) * L2.lo))) = q11EdgeS004G018082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (266607855096 : Int) * 137438953472 = (33325981887 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P08LogY * q11EdgeS004G018082P08LogP6) / ((1 : Rat) - (q11EdgeS004G018082P08LogY ^ 2))))) + ((q11EdgeS004G018082P08LogUp - q11EdgeS004G018082P08LogDown) / q11EdgeS004G018082P08LogDown)) + ((q11EdgeS004G018082P08LogK : Rat) * L2.hi))) = q11EdgeS004G018082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G018082P08LogValue : QI := ⟨((266607855089 : Rat) / 1099511627776), ((33325981887 : Rat) / 137438953472)⟩
theorem q11EdgeS004G018082P08LogValue_exact : logI q11EdgeS004G018082P08LogArgument = q11EdgeS004G018082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P08LogArgument q11EdgeS004G018082P08LogK q11EdgeS004G018082P08LogPositive q11EdgeS004G018082P08LogValue q11EdgeS004G018082P08LogK_exact q11EdgeS004G018082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P08LogArgument = N3.frac (2591377469310613445833260375084217647903041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (2591377469310613445833260375084217647903041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2591377469310613445833260375084217647903040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P08LogPositive.lo = N3.frac (266607855089) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082P08LogPositive.hi = N3.frac (33325981887) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G018082P08LogValue.lo = N3.frac (266607855089) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082P08LogValue.hi = N3.frac (33325981887) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (266607855089 : Int) * 1099511627776 = (266607855089 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082P08LogPositive.lo = q11EdgeS004G018082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33325981887 : Int) * 137438953472 = (33325981887 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G018082P08LogPositive.hi = q11EdgeS004G018082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P08AtanMagnitude : Rat := ((1199100240723664099679 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082P08AtanReduced : Rat := ((1074027970775000000000 : Rat) / 1199100240723664099679)
def q11EdgeS004G018082P08AtanRatio : Rat := ((698811160929007700963 : Rat) / 8018484875219656398716)
def q11EdgeS004G018082P08AtanDown : Rat := ((23955616585 : Rat) / 274877906944)
def q11EdgeS004G018082P08AtanUp : Rat := ((95822466341 : Rat) / 1099511627776)
def q11EdgeS004G018082P08AtanIndex : Nat := 3
theorem q11EdgeS004G018082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P08AtanArgument = q11EdgeS004G018082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P08AtanArgument = N3.frac (1199100240723664099679) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (1199100240723664099679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1199100240723664099679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P08AtanMagnitude = N3.frac (1199100240723664099679) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1199100240723664099679 : Int) * 1074027970775000000000 = (1199100240723664099679 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082P08AtanArgument = q11EdgeS004G018082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P08AtanMagnitude = q11EdgeS004G018082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P08AtanMagnitude = N3.frac (1199100240723664099679) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (1199100240723664099679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125072269948664099678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (1199100240723664099679 : Int) = (1074027970775000000000 : Int) * 1 * (1199100240723664099679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P08AtanMagnitude) = N3.frac (1074027970775000000000) (1199100240723664099679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P08AtanReduced = N3.frac (1074027970775000000000) (1199100240723664099679) := rfl
  have hInt14 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 1199100240723664099679 = (1074027970775000000000 : Int) * 1199100240723664099679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P08AtanMagnitude) = q11EdgeS004G018082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P08AtanIndex_exact : atIdx q11EdgeS004G018082P08AtanReduced = q11EdgeS004G018082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P08AtanReduced = N3.frac (1074027970775000000000) (1199100240723664099679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1199100240723664099679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199100240723664099678 rfl
  have hInt12 : (1 : Int) * 1199100240723664099679 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393123525476335900321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1199100240723664099679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199100240723664099678 rfl
  have hInt24 : (3 : Int) * 1199100240723664099679 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4994923044029007700963 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1199100240723664099679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199100240723664099678 rfl
  have hInt36 : (5 : Int) * 1199100240723664099679 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2596722562581679501605 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G018082P08AtanIndex]
theorem q11EdgeS004G018082P08AtanRatio_exact : (q11EdgeS004G018082P08AtanReduced - (q11EdgeS004G018082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P08AtanReduced * ((q11EdgeS004G018082P08AtanIndex : Rat) / 4)) = q11EdgeS004G018082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P08AtanReduced = N3.frac (1074027970775000000000) (1199100240723664099679) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G018082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G018082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4796400962894656398716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 4 - (3 : Int) * 1199100240723664099679) * (4796400962894656398716 : Int) = (698811160929007700963 : Int) * 1199100240723664099679 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082P08AtanReduced - ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (698811160929007700963) (4796400962894656398716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (3 : Int) * (1199100240723664099679 : Int) = (805520978081250000000 : Int) * 1199100240723664099679 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082P08AtanReduced * ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (805520978081250000000) (1199100240723664099679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1199100240723664099679 + (805520978081250000000 : Int) * 1) * (1199100240723664099679 : Int) = (2004621218804914099679 : Int) * 1 * 1199100240723664099679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P08AtanReduced * ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2004621218804914099679) (1199100240723664099679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4796400962894656398716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1199100240723664099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8018484875219656398716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2004621218804914099679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (698811160929007700963 : Int) * 1199100240723664099679 * (8018484875219656398716 : Int) = (698811160929007700963 : Int) * 4796400962894656398716 * (2004621218804914099679 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P08AtanReduced - ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P08AtanReduced * ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (698811160929007700963) (8018484875219656398716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P08AtanRatio = N3.frac (698811160929007700963) (8018484875219656398716) := rfl
  have hInt35 : (8018484875219656398716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8018484875219656398716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (698811160929007700963 : Int) * 8018484875219656398716 = (698811160929007700963 : Int) * 8018484875219656398716 := rfl
  have hBridge38 : ((q11EdgeS004G018082P08AtanReduced - ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P08AtanReduced * ((q11EdgeS004G018082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P08AtanDown_exact : rdn q11EdgeS004G018082P08AtanRatio = q11EdgeS004G018082P08AtanDown := by
  have hBridge1 : q11EdgeS004G018082P08AtanRatio = N3.frac (698811160929007700963) (8018484875219656398716) := rfl
  have hInt2 : 0 < (8018484875219656398716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95822466340 : Int) * 8018484875219656398716 ≤ (698811160929007700963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7554924289938043528848 rfl
  have hInt4 : (698811160929007700963 : Int) * 1099511627776 < ((95822466340 : Int)+1) * 8018484875219656398716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463560585281612869867 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P08AtanRatio) = N3.frac (95822466340) 1099511627776 := root129_rdn_cert (95822466340 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95822466340 : Int) * 274877906944 = (23955616585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P08AtanRatio) = q11EdgeS004G018082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P08AtanUp_exact : rup q11EdgeS004G018082P08AtanRatio = q11EdgeS004G018082P08AtanUp := by
  have hBridge1 : q11EdgeS004G018082P08AtanRatio = N3.frac (698811160929007700963) (8018484875219656398716) := rfl
  have hInt2 : 0 < (8018484875219656398716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95822466341 : Int)-1) * 8018484875219656398716 < (698811160929007700963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7554924289938043528847 rfl
  have hInt4 : (698811160929007700963 : Int) * 1099511627776 ≤ (95822466341 : Int) * 8018484875219656398716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463560585281612869868 rfl
  have hBridge5 : (rup q11EdgeS004G018082P08AtanRatio) = N3.frac (95822466341) 1099511627776 := root129_rup_cert (95822466341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P08AtanUp = N3.frac (95822466341) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95822466341 : Int) * 1099511627776 = (95822466341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P08AtanRatio) = q11EdgeS004G018082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P08AtanH0 : Rat := ((1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G018082P08AtanH1 : Rat := ((7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G018082P08AtanH2 : Rat := ((297319676608245639784078007075618529065832598755041593702221093919878133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G018082P08AtanH3 : Rat := ((561872074774264889715107600898478903366014757279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G018082P08AtanH4 : Rat := ((825971656891349814050471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G018082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P08AtanP1 : Rat := ((573871565967527062225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G018082P08AtanP2 : Rat := ((329328574226021764693934880387739021950625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G018082P08AtanP3 : Rat := ((188992304608940081756620846959432640435380426296007995252640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G018082P08AtanP4 : Rat := ((108457309801744326970320079329269786380585232962075630292590199743227255579937890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G018082P08AtanP5 : Rat := ((62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G018082P08AtanP6 : Rat := ((35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G018082P08AtanH6_exact : hsum (-q11EdgeS004G018082P08AtanDown ^ 2) 6 0 = q11EdgeS004G018082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge8 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (-573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P08AtanH5_exact : hsum (-q11EdgeS004G018082P08AtanDown ^ 2) 5 1 = q11EdgeS004G018082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge8 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (-573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-573871565967527062225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH6)) = q11EdgeS004G018082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P08AtanDown ^ 2) 5 0 q11EdgeS004G018082P08AtanH6 q11EdgeS004G018082P08AtanH5 q11EdgeS004G018082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_88c8ab2658920463 : q11EdgeS004G018082P08AtanH4 = N3.frac (825971656891349814050471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanH4_exact : hsum (-q11EdgeS004G018082P08AtanDown ^ 2) 4 2 = q11EdgeS004G018082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge8 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (-573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P08AtanH4 = N3.frac (825971656891349814050471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_88c8ab2658920463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-573871565967527062225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-573871565967527062225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH5) = N3.frac (-573871565967527062225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-573871565967527062225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825971656891349814050471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH5)) = N3.frac (825971656891349814050471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825971656891349814050471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825971656891349814050471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH5)) = q11EdgeS004G018082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P08AtanDown ^ 2) 4 1 q11EdgeS004G018082P08AtanH5 q11EdgeS004G018082P08AtanH4 q11EdgeS004G018082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_31636bdc7ca7d64a : q11EdgeS004G018082P08AtanH3 = N3.frac (561872074774264889715107600898478903366014757279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanH3_exact : hsum (-q11EdgeS004G018082P08AtanDown ^ 2) 3 3 = q11EdgeS004G018082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge8 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (-573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P08AtanH3 = N3.frac (561872074774264889715107600898478903366014757279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_31636bdc7ca7d64a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P08AtanH4 = N3.frac (825971656891349814050471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_88c8ab2658920463
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-573871565967527062225 : Int) * (825971656891349814050471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-474001648185031883424806143360167234507557975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH4) = N3.frac (-474001648185031883424806143360167234507557975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-474001648185031883424806143360167234507557975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561872074774264889715107600898478903366014757279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH4)) = N3.frac (561872074774264889715107600898478903366014757279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561872074774264889715107600898478903366014757279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561872074774264889715107600898478903366014757279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH4)) = q11EdgeS004G018082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P08AtanDown ^ 2) 3 2 q11EdgeS004G018082P08AtanH4 q11EdgeS004G018082P08AtanH3 q11EdgeS004G018082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_55fa1aa7cf615caf : q11EdgeS004G018082P08AtanH2 = N3.frac (297319676608245639784078007075618529065832598755041593702221093919878133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanH2_exact : hsum (-q11EdgeS004G018082P08AtanDown ^ 2) 2 4 = q11EdgeS004G018082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge8 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (-573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P08AtanH2 = N3.frac (297319676608245639784078007075618529065832598755041593702221093919878133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_55fa1aa7cf615caf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P08AtanH3 = N3.frac (561872074774264889715107600898478903366014757279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_31636bdc7ca7d64a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-573871565967527062225 : Int) * (561872074774264889715107600898478903366014757279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-322442407424130851837971241851027168691211720417654793651147304685775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH3) = N3.frac (-322442407424130851837971241851027168691211720417654793651147304685775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-322442407424130851837971241851027168691211720417654793651147304685775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297319676608245639784078007075618529065832598755041593702221093919878133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH3)) = N3.frac (297319676608245639784078007075618529065832598755041593702221093919878133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297319676608245639784078007075618529065832598755041593702221093919878133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297319676608245639784078007075618529065832598755041593702221093919878133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH3)) = q11EdgeS004G018082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P08AtanDown ^ 2) 2 3 q11EdgeS004G018082P08AtanH3 q11EdgeS004G018082P08AtanH2 q11EdgeS004G018082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45e217b37fb5eae3 : q11EdgeS004G018082P08AtanH1 = N3.frac (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanH1_exact : hsum (-q11EdgeS004G018082P08AtanDown ^ 2) 1 5 = q11EdgeS004G018082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge8 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (-573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P08AtanH1 = N3.frac (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_45e217b37fb5eae3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P08AtanH2 = N3.frac (297319676608245639784078007075618529065832598755041593702221093919878133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_55fa1aa7cf615caf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-573871565967527062225 : Int) * (297319676608245639784078007075618529065832598755041593702221093919878133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-34124661681626530091555612814804171226822660065482711783018069741240897050342728910301565185 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH2) = N3.frac (-34124661681626530091555612814804171226822660065482711783018069741240897050342728910301565185) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-34124661681626530091555612814804171226822660065482711783018069741240897050342728910301565185 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH2)) = N3.frac (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH2)) = q11EdgeS004G018082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P08AtanDown ^ 2) 1 4 q11EdgeS004G018082P08AtanH2 q11EdgeS004G018082P08AtanH1 q11EdgeS004G018082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4fd14b1e19a3d383 : q11EdgeS004G018082P08AtanH0 = N3.frac (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanH0_exact : hsum (-q11EdgeS004G018082P08AtanDown ^ 2) 0 6 = q11EdgeS004G018082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge8 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (-573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P08AtanH0 = N3.frac (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4fd14b1e19a3d383
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P08AtanH1 = N3.frac (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_45e217b37fb5eae3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-573871565967527062225 : Int) * (7494760306850634044756619651546257512019404522923817670568157031072552386874949737143535136511 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-4301029833843637002274494862744546844897835693235841707641961692873711085706517516656430906045076723494552166396975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH1) = N3.frac (-4301029833843637002274494862744546844897835693235841707641961692873711085706517516656430906045076723494552166396975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-4301029833843637002274494862744546844897835693235841707641961692873711085706517516656430906045076723494552166396975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH1)) = N3.frac (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P08AtanDown ^ 2)) * q11EdgeS004G018082P08AtanH1)) = q11EdgeS004G018082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P08AtanDown ^ 2) 0 5 q11EdgeS004G018082P08AtanH1 q11EdgeS004G018082P08AtanH0 q11EdgeS004G018082P08AtanH1_exact hBridge33
theorem q11EdgeS004G018082P08AtanP0_exact : (q11EdgeS004G018082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddef793ef9f6a1b8 : q11EdgeS004G018082P08AtanP1 = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanP1_exact : (q11EdgeS004G018082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P08AtanP1 = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ddef793ef9f6a1b8
  have hBridge2 : q11EdgeS004G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge10 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (573871565967527062225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08AtanP0 * (q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (573871565967527062225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (573871565967527062225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P08AtanP0 * (q11EdgeS004G018082P08AtanDown ^ 2)) = q11EdgeS004G018082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08AtanDown ^ 2) 0 q11EdgeS004G018082P08AtanP0 q11EdgeS004G018082P08AtanP1 q11EdgeS004G018082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_105aab6ba6261049 : q11EdgeS004G018082P08AtanP2 = N3.frac (329328574226021764693934880387739021950625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanP2_exact : (q11EdgeS004G018082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P08AtanP2 = N3.frac (329328574226021764693934880387739021950625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_105aab6ba6261049
  have hBridge2 : q11EdgeS004G018082P08AtanP1 = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ddef793ef9f6a1b8
  have hBridge3 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge10 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (573871565967527062225 : Int) * (573871565967527062225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (329328574226021764693934880387739021950625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08AtanP1 * (q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (329328574226021764693934880387739021950625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329328574226021764693934880387739021950625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (329328574226021764693934880387739021950625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P08AtanP1 * (q11EdgeS004G018082P08AtanDown ^ 2)) = q11EdgeS004G018082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08AtanDown ^ 2) 1 q11EdgeS004G018082P08AtanP1 q11EdgeS004G018082P08AtanP2 q11EdgeS004G018082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c808ea3a29e55cfd : q11EdgeS004G018082P08AtanP3 = N3.frac (188992304608940081756620846959432640435380426296007995252640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanP3_exact : (q11EdgeS004G018082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P08AtanP3 = N3.frac (188992304608940081756620846959432640435380426296007995252640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c808ea3a29e55cfd
  have hBridge2 : q11EdgeS004G018082P08AtanP2 = N3.frac (329328574226021764693934880387739021950625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_105aab6ba6261049
  have hBridge3 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge10 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329328574226021764693934880387739021950625 : Int) * (573871565967527062225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (188992304608940081756620846959432640435380426296007995252640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08AtanP2 * (q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (188992304608940081756620846959432640435380426296007995252640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188992304608940081756620846959432640435380426296007995252640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (188992304608940081756620846959432640435380426296007995252640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P08AtanP2 * (q11EdgeS004G018082P08AtanDown ^ 2)) = q11EdgeS004G018082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08AtanDown ^ 2) 2 q11EdgeS004G018082P08AtanP2 q11EdgeS004G018082P08AtanP3 q11EdgeS004G018082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf231be92dabb6d9 : q11EdgeS004G018082P08AtanP4 = N3.frac (108457309801744326970320079329269786380585232962075630292590199743227255579937890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanP4_exact : (q11EdgeS004G018082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P08AtanP4 = N3.frac (108457309801744326970320079329269786380585232962075630292590199743227255579937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf231be92dabb6d9
  have hBridge2 : q11EdgeS004G018082P08AtanP3 = N3.frac (188992304608940081756620846959432640435380426296007995252640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c808ea3a29e55cfd
  have hBridge3 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge10 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188992304608940081756620846959432640435380426296007995252640625 : Int) * (573871565967527062225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (108457309801744326970320079329269786380585232962075630292590199743227255579937890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08AtanP3 * (q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (108457309801744326970320079329269786380585232962075630292590199743227255579937890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108457309801744326970320079329269786380585232962075630292590199743227255579937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (108457309801744326970320079329269786380585232962075630292590199743227255579937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P08AtanP3 * (q11EdgeS004G018082P08AtanDown ^ 2)) = q11EdgeS004G018082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08AtanDown ^ 2) 3 q11EdgeS004G018082P08AtanP3 q11EdgeS004G018082P08AtanP4 q11EdgeS004G018082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_31bf0128d3b1009a : q11EdgeS004G018082P08AtanP5 = N3.frac (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanP5_exact : (q11EdgeS004G018082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P08AtanP5 = N3.frac (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31bf0128d3b1009a
  have hBridge2 : q11EdgeS004G018082P08AtanP4 = N3.frac (108457309801744326970320079329269786380585232962075630292590199743227255579937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf231be92dabb6d9
  have hBridge3 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge10 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108457309801744326970320079329269786380585232962075630292590199743227255579937890625 : Int) * (573871565967527062225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08AtanP4 * (q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P08AtanP4 * (q11EdgeS004G018082P08AtanDown ^ 2)) = q11EdgeS004G018082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08AtanDown ^ 2) 4 q11EdgeS004G018082P08AtanP4 q11EdgeS004G018082P08AtanP5 q11EdgeS004G018082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a46daeef39102811 : q11EdgeS004G018082P08AtanP6 = N3.frac (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanP6_exact : (q11EdgeS004G018082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P08AtanP6 = N3.frac (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a46daeef39102811
  have hBridge2 : q11EdgeS004G018082P08AtanP5 = N3.frac (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31bf0128d3b1009a
  have hBridge3 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23955616585 : Int) * (23955616585 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (573871565967527062225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P08AtanDown ^ 2) = (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanDown) := pow_two q11EdgeS004G018082P08AtanDown
  have hBridge10 : (q11EdgeS004G018082P08AtanDown ^ 2) = N3.frac (573871565967527062225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62240566216552238977637678329765823738819478127096873828384415245563436453704555827574124089369619140625 : Int) * (573871565967527062225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P08AtanP5 * (q11EdgeS004G018082P08AtanDown ^ 2)) = N3.frac (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P08AtanP5 * (q11EdgeS004G018082P08AtanDown ^ 2)) = q11EdgeS004G018082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P08AtanDown ^ 2) 5 q11EdgeS004G018082P08AtanP5 q11EdgeS004G018082P08AtanP6 q11EdgeS004G018082P08AtanP5_exact hBridge19
def q11EdgeS004G018082P08AtanSeries : QI := ⟨((40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915 : Rat) / (9009 * 2 ^ 494)), ((40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G018082P08AtanShifted : QI := ⟨((160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G018082P08AtanPositive : QI := ⟨((184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G018082P08AtanValue : QI := ⟨((923990903271 : Rat) / 1099511627776), ((923990903273 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d7147a749965b0b3 : q11EdgeS004G018082P08AtanSeries.lo = N3.frac (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_274e171f66b1b20a : q11EdgeS004G018082P08AtanSeries.hi = N3.frac (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanSeries_exact : atser q11EdgeS004G018082P08AtanRatio = q11EdgeS004G018082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P08AtanRatio q11EdgeS004G018082P08AtanDown q11EdgeS004G018082P08AtanUp q11EdgeS004G018082P08AtanH0 q11EdgeS004G018082P08AtanP6 q11EdgeS004G018082P08AtanSeries
    q11EdgeS004G018082P08AtanDown_exact q11EdgeS004G018082P08AtanUp_exact q11EdgeS004G018082P08AtanH0_exact q11EdgeS004G018082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P08AtanDown = N3.frac (23955616585) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082P08AtanUp = N3.frac (95822466341) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P08AtanH0 = N3.frac (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4fd14b1e19a3d383
  have hBridge7 : q11EdgeS004G018082P08AtanP6 = N3.frac (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a46daeef39102811
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23955616585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23955616585 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (23955616585 : Int) * (1702298363547492243879561429474725726087618371458798817097868496378519113142266417090223976258657831968942522663766993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (40779606910416664632640086522451047442190717822469091587048080119994264904530368845735096927026549809355342700835874956086378905 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanH0) = N3.frac (40779606910416664632640086522451047442190717822469091587048080119994264904530368845735096927026549809355342700835874956086378905) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23955616585 : Int) * (35718091201398394469072305412349219737378357379507527252420189301739610684979977137328073862622039128299814787421035400390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (855648897968761953735680789100258232152550322460587658980416568225592987076549550703897228809533532128417985973971605015469771728515625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanP6) = N3.frac (855648897968761953735680789100258232152550322460587658980416568225592987076549550703897228809533532128417985973971605015469771728515625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (855648897968761953735680789100258232152550322460587658980416568225592987076549550703897228809533532128417985973971605015469771728515625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (855648897968761953735680789100258232152550322460587658980416568225592987076549550703897228809533532128417985973971605015469771728515625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanP6) / (13 : Rat)) = N3.frac (855648897968761953735680789100258232152550322460587658980416568225592987076549550703897228809533532128417985973971605015469771728515625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((40779606910416664632640086522451047442190717822469091587048080119994264904530368845735096927026549809355342700835874956086378905 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (855648897968761953735680789100258232152550322460587658980416568225592987076549550703897228809533532128417985973971605015469771728515625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanH0) - ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanP6) / (13 : Rat))) = N3.frac (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((40779606910416664632640086522451047442190717822469091587048080119994264904530368845735096927026549809355342700835874956086378905 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (855648897968761953735680789100258232152550322460587658980416568225592987076549550703897228809533532128417985973971605015469771728515625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40055859762537605890430506164493299850698205502344379201918209214782128060827494143525412823615772418355367949511370696141599271962684768755906569767165 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanH0) + ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanP6) / (13 : Rat))) = N3.frac (40055859762537605890430506164493299850698205502344379201918209214782128060827494143525412823615772418355367949511370696141599271962684768755906569767165) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95822466341 : Int) * 274877906944 - (23955616585 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G018082P08AtanUp - q11EdgeS004G018082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((40055859762537605890430506164493299850698205502344379201918209214782128060827494143525412823615772418355367949511370696141599271962684768755906569767165 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanH0) + ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P08AtanUp - q11EdgeS004G018082P08AtanDown)) = N3.frac (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082P08AtanSeries.lo = N3.frac (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7147a749965b0b3
  have hBridge52 : q11EdgeS004G018082P08AtanSeries.hi = N3.frac (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_274e171f66b1b20a
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanH0) - ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanP6) / (13 : Rat))) = q11EdgeS004G018082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanH0) + ((q11EdgeS004G018082P08AtanDown * q11EdgeS004G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P08AtanUp - q11EdgeS004G018082P08AtanDown)) = q11EdgeS004G018082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a01f2333b74f0387 : q11EdgeS004G018082P08AtanShifted.lo = N3.frac (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cddd15083dab268e : q11EdgeS004G018082P08AtanShifted.hi = N3.frac (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanShifted_exact : atanS q11EdgeS004G018082P08AtanReduced = q11EdgeS004G018082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P08AtanReduced q11EdgeS004G018082P08AtanRatio q11EdgeS004G018082P08AtanIndex q11EdgeS004G018082P08AtanSeries q11EdgeS004G018082P08AtanShifted
    q11EdgeS004G018082P08AtanIndex_exact q11EdgeS004G018082P08AtanRatio_exact q11EdgeS004G018082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P08AtanSeries.lo = N3.frac (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7147a749965b0b3
  have hBridge9 : q11EdgeS004G018082P08AtanSeries.hi = N3.frac (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_274e171f66b1b20a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (40055859762536419961057921460425422197124512544434615767171278840286781203463933471645324725938496816796237936035840708813039347318133327652290847110915 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G018082P08AtanSeries.lo) = N3.frac (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (40055859762956683654729970003018666774555039604743864323097860312706988553910270421708683344655494349611706891088132907799253799770890415224526693665021 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G018082P08AtanSeries.hi) = N3.frac (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P08AtanShifted.lo = N3.frac (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a01f2333b74f0387
  have hBridge21 : q11EdgeS004G018082P08AtanShifted.hi = N3.frac (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cddd15083dab268e
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G018082P08AtanSeries.lo) = q11EdgeS004G018082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G018082P08AtanSeries.hi) = q11EdgeS004G018082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2df0bccf7059356b : q11EdgeS004G018082P08AtanPositive.lo = N3.frac (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82e89afc81d4f4bc : q11EdgeS004G018082P08AtanPositive.hi = N3.frac (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P08AtanPositive_exact : atanP q11EdgeS004G018082P08AtanMagnitude = q11EdgeS004G018082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P08AtanMagnitude q11EdgeS004G018082P08AtanReduced q11EdgeS004G018082P08AtanShifted q11EdgeS004G018082P08AtanPositive
    q11EdgeS004G018082P08AtanReduced_exact q11EdgeS004G018082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P08AtanMagnitude = N3.frac (1199100240723664099679) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (1199100240723664099679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125072269948664099678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P08AtanShifted.lo = N3.frac (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a01f2333b74f0387
  have hBridge24 : q11EdgeS004G018082P08AtanShifted.hi = N3.frac (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cddd15083dab268e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (160488540459071803832844042993963696714768987023063918400847189012245992188043748257100288069929541646677140376390030084245345137223815757482175974933832501443595800609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P08AtanShifted.hi) = N3.frac (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (160488540458871406487237797277209319863281063178618334071319416478146061356872023038064893423927952682474636565677999768198793797193073750849899108768398189323385892831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P08AtanShifted.lo) = N3.frac (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P08AtanPositive.lo = N3.frac (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2df0bccf7059356b
  have hBridge46 : q11EdgeS004G018082P08AtanPositive.hi = N3.frac (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82e89afc81d4f4bc
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P08AtanShifted.hi) = q11EdgeS004G018082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P08AtanShifted.lo) = q11EdgeS004G018082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P08AtanValue_exact : atanI q11EdgeS004G018082P08AtanArgument = q11EdgeS004G018082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P08AtanArgument q11EdgeS004G018082P08AtanMagnitude q11EdgeS004G018082P08AtanPositive q11EdgeS004G018082P08AtanValue
    q11EdgeS004G018082P08AtanMagnitude_exact q11EdgeS004G018082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P08AtanArgument = N3.frac (1199100240723664099679) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (1199100240723664099679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1199100240723664099679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P08AtanPositive.lo = N3.frac (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2df0bccf7059356b
  have hBridge10 : q11EdgeS004G018082P08AtanPositive.hi = N3.frac (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82e89afc81d4f4bc
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (923990903271 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112380508867944275894036554725090476881058880868053358683188577257339896570878470116823604134821014887418538658337029690296201740987286872551224202475036313280741113856 rfl
  have hInt13 : (184642811763795460467337951263388036387573988324155884900960785664133824853483011197635914105984021001122661837485220350782570332478250655191770822595253136833412132831 : Int) * 1099511627776 < ((923990903271 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107336934021093021078751019049961360997762374344983556145640680940042712765272064818050127759702416113978967767231347385212320234752620645607902325524963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P08AtanPositive.lo) = N3.frac (923990903271) 1099511627776 := root129_rdn_cert (923990903271 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((923990903273 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113002278856329264910610281202683504903690545694191270999207453689705174667418564435038091293151198018704800415567019587163421680017391635585143986244085240030480564223 rfl
  have hInt17 : (184642811763995857814042784194587599723925850037476728419882664474298940258798882707658221798666362639999534307669867821836109204636834547201590298639386986544417673249 : Int) * 1099511627776 ≤ (923990903273 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106715164032708032062177292572368332975130709518845643829621804507677434668731970499835640601372232982692706010001357488345100295722515882573982541755914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G018082P08AtanPositive.hi) = N3.frac (923990903273) 1099511627776 := root129_rup_cert (923990903273 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P08AtanValue.lo = N3.frac (923990903271) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082P08AtanValue.hi = N3.frac (923990903273) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (923990903271 : Int) * 1099511627776 = (923990903271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P08AtanPositive.lo) = q11EdgeS004G018082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (923990903273 : Int) * 1099511627776 = (923990903273 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P08AtanPositive.hi) = q11EdgeS004G018082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P08 : EV := ⟨⟨((-29135827653 : Rat) / 274877906944), ((-58271655303 : Rat) / 549755813888)⟩, ⟨((266607855089 : Rat) / 2199023255552), ((33325981887 : Rat) / 274877906944)⟩, ⟨((923990903271 : Rat) / 1099511627776), ((923990903273 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082P08AtU_exact : edge q11EdgeS004G018082P08U q11EdgeS004G018082Y = q11EdgeS004G018082P08 := by
  refine q11Edge082_exact q11EdgeS004G018082P08U q11EdgeS004G018082Y q11EdgeS004G018082P08LogArgument q11EdgeS004G018082P08AtanArgument q11EdgeS004G018082P08LogValue q11EdgeS004G018082P08AtanValue q11EdgeS004G018082P08
    q11EdgeS004G018082P08LogArgument_exact q11EdgeS004G018082P08AtanArgument_exact q11EdgeS004G018082P08LogValue_exact q11EdgeS004G018082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P08U = N3.frac (1199100240723664099679) (1425974688813266605000) := rfl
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
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (1199100240723664099679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1199100240723664099679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P08LogValue.lo = N3.frac (266607855089) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082P08LogValue.hi = N3.frac (33325981887) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (266607855089 : Int) * (2199023255552 : Int) = (266607855089 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.lo) = N3.frac (266607855089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (33325981887 : Int) * (274877906944 : Int) = (33325981887 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.hi) = N3.frac (33325981887) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P08AtanValue.lo = N3.frac (923990903271) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082P08AtanValue.hi = N3.frac (923990903273) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((266607855089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1932415400463 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1932415400463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1199100240723664099679 : Int) * (-1932415400463 : Int) * (3135751502528899645134822440960000 : Int) = (-2317159771873299062101891134751377 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2317159771873299062101891134751377) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (923990903271 : Int) * (4899611722701405695523160064 : Int) = (3101225233920973249703203125 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.lo) = N3.frac (3101225233920973249703203125) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2317159771873299062101891134751377 : Int) * 4899611722701405695523160064 + (3101225233920973249703203125 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (-332375622163876182291841134751377 : Int) * 3135751502528899645134822440960000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.lo)) = N3.frac (-332375622163876182291841134751377) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((33325981887 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-241551925057 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.hi) - (1 : Rat)) = N3.frac (-241551925057) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (391968937816112455641852805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1199100240723664099679 : Int) * (-241551925057 : Int) * (391968937816112455641852805120000 : Int) = (-289644971483113170052103185756703 : Int) * 1425974688813266605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.hi) - (1 : Rat))) = N3.frac (-289644971483113170052103185756703) (391968937816112455641852805120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (923990903273 : Int) * (4899611722701405695523160064 : Int) = (3101225233927685924520546875 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.hi) = N3.frac (3101225233927685924520546875) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (391968937816112455641852805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (391968937816112455641852805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-289644971483113170052103185756703 : Int) * 4899611722701405695523160064 + (3101225233927685924520546875 : Int) * 391968937816112455641852805120000) * (391968937816112455641852805120000 : Int) = (-41546952768898296090459435756703 : Int) * 391968937816112455641852805120000 * 4899611722701405695523160064 := rfl
  have hBridge77 : ((q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.hi)) = N3.frac (-41546952768898296090459435756703) (391968937816112455641852805120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-116543310612 : Int) * 3135751502528899645134822440960000 ≤ (-332375622163876182291841134751377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2807010232105433999787825140072448 rfl
  have hInt80 : (-332375622163876182291841134751377 : Int) * 1099511627776 < ((-116543310612 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328741270423465645346997300887551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.lo))) = N3.frac (-116543310612) 1099511627776 := root129_rdn_cert (-116543310612 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (391968937816112455641852805120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-116543310606 : Int)-1) * 391968937816112455641852805120000 < (-41546952768898296090459435756703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135106286496089863523386074857471 rfl
  have hInt84 : (-41546952768898296090459435756703 : Int) * 1099511627776 ≤ (-116543310606 : Int) * 391968937816112455641852805120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256862651320022592118466730262528 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.hi))) = N3.frac (-116543310606) 1099511627776 := root129_rup_cert (-116543310606 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P08.g.lo = N3.frac (-29135827653) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-116543310612 : Int) * 274877906944 = (-29135827653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.lo))) = q11EdgeS004G018082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P08.g.hi = N3.frac (-58271655303) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-116543310606 : Int) * 549755813888 = (-58271655303 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P08AtanValue.hi))) = q11EdgeS004G018082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P08.l.lo = N3.frac (266607855089) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (266607855089 : Int) * 2199023255552 = (266607855089 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.lo) = q11EdgeS004G018082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P08.l.hi = N3.frac (33325981887) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (33325981887 : Int) * 274877906944 = (33325981887 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P08LogValue.hi) = q11EdgeS004G018082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P08.a.lo = N3.frac (923990903271) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (923990903271 : Int) * 1099511627776 = (923990903271 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082P08AtanValue.lo = q11EdgeS004G018082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P08.a.hi = N3.frac (923990903273) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (923990903273 : Int) * 1099511627776 = (923990903273 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082P08AtanValue.hi = q11EdgeS004G018082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P08_exact : edge (q11EdgeS004G018082X - pinnedEdge 8) q11EdgeS004G018082Y = q11EdgeS004G018082P08 := by
  rw [q11EdgeS004G018082P08U_exact]
  exact q11EdgeS004G018082P08AtU_exact

end Li2Lean.P0.Q11Data
end
