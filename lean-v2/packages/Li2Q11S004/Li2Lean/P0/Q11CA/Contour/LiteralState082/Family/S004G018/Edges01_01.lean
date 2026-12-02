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
def q11EdgeS004G018082P01U : Rat := ((1223414046717636189527 : Rat) / 712987344406633302500)
def q11EdgeS004G018082P01LogArgument : Rat := ((1785125950207788568410657743002832264483729 : Rat) / 508350953284023132828197762702056506250000)
def q11EdgeS004G018082P01AtanArgument : Rat := ((1223414046717636189527 : Rat) / 537013985387500000000)
theorem q11EdgeS004G018082P01U_exact : q11EdgeS004G018082X - pinnedEdge 1 = q11EdgeS004G018082P01U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (12 : Int) * 1425974688813266605000) * (712987344406633302500 : Int) = (1223414046717636189527 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 1) = N3.frac (1223414046717636189527) (712987344406633302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P01U = N3.frac (1223414046717636189527) (712987344406633302500) := rfl
  have hInt9 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1223414046717636189527 : Int) * 712987344406633302500 = (1223414046717636189527 : Int) * 712987344406633302500 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 1) = q11EdgeS004G018082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P01LogArgument_exact : q11EdgeS004G018082P01U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P01LogArgument := by
  have hBridge1 : q11EdgeS004G018082P01U = N3.frac (1223414046717636189527) (712987344406633302500) := rfl
  have hInt2 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1223414046717636189527 : Int) * (1223414046717636189527 : Int) * (508350953284023132828197762702056506250000 : Int) = (1496741929706022504885501493002832264483729 : Int) * 712987344406633302500 * 712987344406633302500 := rfl
  have hBridge6 : (q11EdgeS004G018082P01U * q11EdgeS004G018082P01U) = N3.frac (1496741929706022504885501493002832264483729) (508350953284023132828197762702056506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01U ^ 2) = (q11EdgeS004G018082P01U * q11EdgeS004G018082P01U) := pow_two q11EdgeS004G018082P01U
  have hBridge8 : (q11EdgeS004G018082P01U ^ 2) = N3.frac (1496741929706022504885501493002832264483729) (508350953284023132828197762702056506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1496741929706022504885501493002832264483729 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 508350953284023132828197762702056506250000) * (508350953284023132828197762702056506250000 : Int) = (1785125950207788568410657743002832264483729 : Int) * 508350953284023132828197762702056506250000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P01U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (1785125950207788568410657743002832264483729) (508350953284023132828197762702056506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P01LogArgument = N3.frac (1785125950207788568410657743002832264483729) (508350953284023132828197762702056506250000) := rfl
  have hInt23 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1785125950207788568410657743002832264483729 : Int) * 508350953284023132828197762702056506250000 = (1785125950207788568410657743002832264483729 : Int) * 508350953284023132828197762702056506250000 := rfl
  have hBridge26 : ((q11EdgeS004G018082P01U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P01AtanArgument_exact : q11EdgeS004G018082P01U / q11EdgeS004G018082Y = q11EdgeS004G018082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P01U = N3.frac (1223414046717636189527) (712987344406633302500) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1223414046717636189527 : Int) * 285194937762653321 * (537013985387500000000 : Int) = (1223414046717636189527 : Int) * 712987344406633302500 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P01U / q11EdgeS004G018082Y) = N3.frac (1223414046717636189527) (537013985387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P01AtanArgument = N3.frac (1223414046717636189527) (537013985387500000000) := rfl
  have hInt10 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223414046717636189527 : Int) * 537013985387500000000 = (1223414046717636189527 : Int) * 537013985387500000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P01U / q11EdgeS004G018082Y) = q11EdgeS004G018082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P01LogK : Int := 2
def q11EdgeS004G018082P01LogDown : Rat := ((241315414899 : Rat) / 274877906944)
def q11EdgeS004G018082P01LogUp : Rat := ((965261659597 : Rat) / 1099511627776)
def q11EdgeS004G018082P01LogY : Rat := ((-33562492045 : Rat) / 516193321843)
theorem q11EdgeS004G018082P01LogK_exact : logRed q11EdgeS004G018082P01LogArgument = q11EdgeS004G018082P01LogK := by
  have hBridge1 : q11EdgeS004G018082P01LogArgument = N3.frac (1785125950207788568410657743002832264483729) (508350953284023132828197762702056506250000) := rfl
  have hInt2 : (508350953284023132828197762702056506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (198568271513394530299435702290229609976369 : Int) * 1785125950207788568410657743002832264483729 + (-697292632337052641584682175336554001829068 : Int) * 508350953284023132828197762702056506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P01LogArgument.num = (1785125950207788568410657743002832264483729 : Int) ∧ q11EdgeS004G018082P01LogArgument.den = (508350953284023132828197762702056506250000 : Nat) := N3.canonical hInt2 (198568271513394530299435702290229609976369) (-697292632337052641584682175336554001829068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1785125950207788568410657743002832264483729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1785125950207788568410657743002832264483729 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1785125950207788568410657743002832264483729 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 508350953284023132828197762702056506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (508350953284023132828197762702056506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 508350953284023132828197762702056506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1785125950207788568410657743002832264483729 : Int) * 1 * (2033403813136092531312791050808226025000000 : Int) = (1785125950207788568410657743002832264483729 : Int) * 508350953284023132828197762702056506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P01LogArgument / pow2z (2 : Int)) = N3.frac (1785125950207788568410657743002832264483729) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1785125950207788568410657743002832264483729 : Int) * 3 ≤ (4 : Int) * 2033403813136092531312791050808226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2778237401921004420019190974224407306548813 rfl
  have hBridge42 : (q11EdgeS004G018082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt45 : (2 : Int) * 2033403813136092531312791050808226025000000 ≤ (1785125950207788568410657743002832264483729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1288570224351180642606391127392044743451187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1785125950207788568410657743002832264483729 : Int) - (Nat.log2 508350953284023132828197762702056506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G018082P01LogDown_exact : rdn (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK) = q11EdgeS004G018082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogArgument = N3.frac (1785125950207788568410657743002832264483729) (508350953284023132828197762702056506250000) := rfl
  have hInt10 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1785125950207788568410657743002832264483729 : Int) * 1 * (2033403813136092531312791050808226025000000 : Int) = (1785125950207788568410657743002832264483729 : Int) * 508350953284023132828197762702056506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK) = N3.frac (1785125950207788568410657743002832264483729) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2033403813136092531312791050808226025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (965261659596 : Int) * 2033403813136092531312791050808226025000000 ≤ (1785125950207788568410657743002832264483729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1564992104841741949937367280618839156456704 rfl
  have hInt18 : (1785125950207788568410657743002832264483729 : Int) * 1099511627776 < ((965261659596 : Int)+1) * 2033403813136092531312791050808226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468411708294350581375423770189386868543295 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK)) = N3.frac (965261659596) 1099511627776 := root129_rdn_cert (965261659596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P01LogDown = N3.frac (241315414899) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (965261659596 : Int) * 274877906944 = (241315414899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK)) = q11EdgeS004G018082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P01LogUp_exact : rup (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK) = q11EdgeS004G018082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogArgument = N3.frac (1785125950207788568410657743002832264483729) (508350953284023132828197762702056506250000) := rfl
  have hInt10 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1785125950207788568410657743002832264483729 : Int) * 1 * (2033403813136092531312791050808226025000000 : Int) = (1785125950207788568410657743002832264483729 : Int) * 508350953284023132828197762702056506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK) = N3.frac (1785125950207788568410657743002832264483729) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2033403813136092531312791050808226025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((965261659597 : Int)-1) * 2033403813136092531312791050808226025000000 < (1785125950207788568410657743002832264483729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564992104841741949937367280618839156456703 rfl
  have hInt18 : (1785125950207788568410657743002832264483729 : Int) * 1099511627776 ≤ (965261659597 : Int) * 2033403813136092531312791050808226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468411708294350581375423770189386868543296 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK)) = N3.frac (965261659597) 1099511627776 := root129_rup_cert (965261659597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P01LogUp = N3.frac (965261659597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (965261659597 : Int) * 1099511627776 = (965261659597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P01LogArgument / pow2z q11EdgeS004G018082P01LogK)) = q11EdgeS004G018082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P01LogY_exact : logCoordinate q11EdgeS004G018082P01LogDown = q11EdgeS004G018082P01LogY := by
  have hBridge1 : q11EdgeS004G018082P01LogDown = N3.frac (241315414899) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((241315414899 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-33562492045 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P01LogDown - (1 : Rat)) = N3.frac (-33562492045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((241315414899 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (516193321843 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P01LogDown + (1 : Rat)) = N3.frac (516193321843) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-33562492045 : Int) * 274877906944 * (516193321843 : Int) = (-33562492045 : Int) * 274877906944 * (516193321843 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P01LogDown - (1 : Rat)) / (q11EdgeS004G018082P01LogDown + (1 : Rat))) = N3.frac (-33562492045) (516193321843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P01LogDown = ((q11EdgeS004G018082P01LogDown - (1 : Rat)) / (q11EdgeS004G018082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P01LogDown = N3.frac (-33562492045) (516193321843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt23 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-33562492045 : Int) * 516193321843 = (-33562492045 : Int) * 516193321843 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P01LogDown = q11EdgeS004G018082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P01LogH0 : Rat := ((932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332 : Rat) / 930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557)
def q11EdgeS004G018082P01LogH1 : Rat := ((1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591 : Rat) / 3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893)
def q11EdgeS004G018082P01LogH2 : Rat := ((13149864464507112893203870062222762963770826837119027146126493603360552032 : Rat) / 65550729432952076215998190552763674871458351690513344115993498785276310785)
def q11EdgeS004G018082P01LogH3 : Rat := ((7052048428717369132287473504698022653440158805599 : Rat) / 49202000510952339523800575179947469967633774716293)
def q11EdgeS004G018082P01LogH4 : Rat := ((2941148968518856984621364 : Rat) / 26379099006015787110748251)
def q11EdgeS004G018082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P01LogP1 : Rat := ((1126440872270688282025 : Rat) / 266455545515310980916649)
def q11EdgeS004G018082P01LogP2 : Rat := ((1268869038721949072962117997625645938100625 : Rat) / 70998557735861961794806024790688989852285389201)
def q11EdgeS004G018082P01LogP3 : Rat := ((1429305946775222059493397416431983638759945176810377672828765625 : Rat) / 18917959432309401505338583132110728678631558929441080552956276705707449)
def q11EdgeS004G018082P01LogP4 : Rat := ((1610028637427163095910079412130340867219032800077313765724551458758061089032625390625 : Rat) / 5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401)
def q11EdgeS004G018082P01LogP5 : Rat := ((1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625 : Rat) / 1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249)
def q11EdgeS004G018082P01LogP6 : Rat := ((2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625 : Rat) / 357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601)
theorem q11EdgeS004G018082P01LogH6_exact : hsum (q11EdgeS004G018082P01LogY ^ 2) 6 0 = q11EdgeS004G018082P01LogH6 := by
  have hBridge1 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt2 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge6 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge8 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P01LogH5_exact : hsum (q11EdgeS004G018082P01LogY ^ 2) 5 1 = q11EdgeS004G018082P01LogH5 := by
  have hBridge1 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt2 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge6 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge8 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126440872270688282025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 266455545515310980916649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH6)) = q11EdgeS004G018082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 5 0 q11EdgeS004G018082P01LogH6 q11EdgeS004G018082P01LogH5 q11EdgeS004G018082P01LogH6_exact hBridge32
theorem q11EdgeS004G018082P01LogH4_exact : hsum (q11EdgeS004G018082P01LogY ^ 2) 4 2 = q11EdgeS004G018082P01LogH4 := by
  have hBridge1 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt2 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge6 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge8 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogH4 = N3.frac (2941148968518856984621364) (26379099006015787110748251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2931011000668420790083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126440872270688282025 : Int) * (1 : Int) * (2931011000668420790083139 : Int) = (1126440872270688282025 : Int) * 266455545515310980916649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH5) = N3.frac (1126440872270688282025) (2931011000668420790083139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2931011000668420790083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26379099006015787110748251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2931011000668420790083139 + (1126440872270688282025 : Int) * 9) * (26379099006015787110748251 : Int) = (2941148968518856984621364 : Int) * 9 * 2931011000668420790083139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH5)) = N3.frac (2941148968518856984621364) (26379099006015787110748251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26379099006015787110748251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26379099006015787110748251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2941148968518856984621364 : Int) * 26379099006015787110748251 = (2941148968518856984621364 : Int) * 26379099006015787110748251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH5)) = q11EdgeS004G018082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 4 1 q11EdgeS004G018082P01LogH5 q11EdgeS004G018082P01LogH4 q11EdgeS004G018082P01LogH5_exact hBridge32
theorem q11EdgeS004G018082P01LogH3_exact : hsum (q11EdgeS004G018082P01LogY ^ 2) 3 3 = q11EdgeS004G018082P01LogH3 := by
  have hBridge1 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt2 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge6 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge8 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogH3 = N3.frac (7052048428717369132287473504698022653440158805599) (49202000510952339523800575179947469967633774716293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P01LogH4 = N3.frac (2941148968518856984621364) (26379099006015787110748251) := rfl
  have hInt19 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26379099006015787110748251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7028857215850334217685796454278209995376253530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126440872270688282025 : Int) * (2941148968518856984621364 : Int) * (7028857215850334217685796454278209995376253530899 : Int) = (3313030409576416371668150059973236866272182100 : Int) * 266455545515310980916649 * 26379099006015787110748251 := rfl
  have hBridge23 : ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH4) = N3.frac (3313030409576416371668150059973236866272182100) (7028857215850334217685796454278209995376253530899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7028857215850334217685796454278209995376253530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49202000510952339523800575179947469967633774716293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7028857215850334217685796454278209995376253530899 + (3313030409576416371668150059973236866272182100 : Int) * 7) * (49202000510952339523800575179947469967633774716293 : Int) = (7052048428717369132287473504698022653440158805599 : Int) * 7 * 7028857215850334217685796454278209995376253530899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH4)) = N3.frac (7052048428717369132287473504698022653440158805599) (49202000510952339523800575179947469967633774716293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49202000510952339523800575179947469967633774716293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49202000510952339523800575179947469967633774716293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7052048428717369132287473504698022653440158805599 : Int) * 49202000510952339523800575179947469967633774716293 = (7052048428717369132287473504698022653440158805599 : Int) * 49202000510952339523800575179947469967633774716293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH4)) = q11EdgeS004G018082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 3 2 q11EdgeS004G018082P01LogH4 q11EdgeS004G018082P01LogH3 q11EdgeS004G018082P01LogH4_exact hBridge32
theorem q11EdgeS004G018082P01LogH2_exact : hsum (q11EdgeS004G018082P01LogY ^ 2) 2 4 = q11EdgeS004G018082P01LogH2 := by
  have hBridge1 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt2 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge6 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge8 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogH2 = N3.frac (13149864464507112893203870062222762963770826837119027146126493603360552032) (65550729432952076215998190552763674871458351690513344115993498785276310785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P01LogH3 = N3.frac (7052048428717369132287473504698022653440158805599) (49202000510952339523800575179947469967633774716293) := rfl
  have hInt19 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49202000510952339523800575179947469967633774716293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13110145886590415243199638110552734974291670338102668823198699757055262157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126440872270688282025 : Int) * (7052048428717369132287473504698022653440158805599 : Int) * (13110145886590415243199638110552734974291670338102668823198699757055262157 : Int) = (7943715583339530000846390334005597895831299803271664585558769261057975 : Int) * 266455545515310980916649 * 49202000510952339523800575179947469967633774716293 := rfl
  have hBridge23 : ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH3) = N3.frac (7943715583339530000846390334005597895831299803271664585558769261057975) (13110145886590415243199638110552734974291670338102668823198699757055262157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13110145886590415243199638110552734974291670338102668823198699757055262157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65550729432952076215998190552763674871458351690513344115993498785276310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13110145886590415243199638110552734974291670338102668823198699757055262157 + (7943715583339530000846390334005597895831299803271664585558769261057975 : Int) * 5) * (65550729432952076215998190552763674871458351690513344115993498785276310785 : Int) = (13149864464507112893203870062222762963770826837119027146126493603360552032 : Int) * 5 * 13110145886590415243199638110552734974291670338102668823198699757055262157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH3)) = N3.frac (13149864464507112893203870062222762963770826837119027146126493603360552032) (65550729432952076215998190552763674871458351690513344115993498785276310785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65550729432952076215998190552763674871458351690513344115993498785276310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65550729432952076215998190552763674871458351690513344115993498785276310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13149864464507112893203870062222762963770826837119027146126493603360552032 : Int) * 65550729432952076215998190552763674871458351690513344115993498785276310785 = (13149864464507112893203870062222762963770826837119027146126493603360552032 : Int) * 65550729432952076215998190552763674871458351690513344115993498785276310785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH3)) = q11EdgeS004G018082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 2 3 q11EdgeS004G018082P01LogH3 q11EdgeS004G018082P01LogH2 q11EdgeS004G018082P01LogH3_exact hBridge32
theorem q11EdgeS004G018082P01LogH1_exact : hsum (q11EdgeS004G018082P01LogY ^ 2) 1 5 = q11EdgeS004G018082P01LogH1 := by
  have hBridge1 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt2 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge6 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge8 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogH1 = N3.frac (1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591) (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P01LogH2 = N3.frac (13149864464507112893203870062222762963770826837119027146126493603360552032) (65550729432952076215998190552763674871458351690513344115993498785276310785) := rfl
  have hInt19 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65550729432952076215998190552763674871458351690513344115993498785276310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126440872270688282025 : Int) * (13149864464507112893203870062222762963770826837119027146126493603360552032 : Int) * (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) = (2962508959528143903676407448823797251276744830015456267725582567099240309631654300039540564960 : Int) * 266455545515310980916649 * 65550729432952076215998190552763674871458351690513344115993498785276310785 := rfl
  have hBridge23 : ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH2) = N3.frac (2962508959528143903676407448823797251276744830015456267725582567099240309631654300039540564960) (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 + (2962508959528143903676407448823797251276744830015456267725582567099240309631654300039540564960 : Int) * 3) * (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) = (1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591 : Int) * 3 * 3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH2)) = N3.frac (1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591) (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591 : Int) * 3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 = (1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591 : Int) * 3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH2)) = q11EdgeS004G018082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 1 4 q11EdgeS004G018082P01LogH2 q11EdgeS004G018082P01LogH1 q11EdgeS004G018082P01LogH2_exact hBridge32
theorem q11EdgeS004G018082P01LogH0_exact : hsum (q11EdgeS004G018082P01LogY ^ 2) 0 6 = q11EdgeS004G018082P01LogH0 := by
  have hBridge1 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt2 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge6 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge8 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P01LogH0 = N3.frac (932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332) (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P01LogH1 = N3.frac (1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591) (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893) := rfl
  have hInt19 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1126440872270688282025 : Int) * (1167386200291781284631124731091310677742420506357365555085732623469422391580126505928550494215591 : Int) * (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) = (1314991529733438529709839170095108200761680137335506611824542563950811289543277301504360857422206592713035027760051775 : Int) * 266455545515310980916649 * 3493271073996759422182344970927460641473431284582050296454021122706969453811484554885532860951893 := rfl
  have hBridge23 : ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH1) = N3.frac (1314991529733438529709839170095108200761680137335506611824542563950811289543277301504360857422206592713035027760051775) (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 + (1314991529733438529709839170095108200761680137335506611824542563950811289543277301504360857422206592713035027760051775 : Int) * 1) * (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) = (932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332 : Int) * 1 * 930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH1)) = N3.frac (932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332) (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332 : Int) * 930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 = (932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332 : Int) * 930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P01LogY ^ 2) * q11EdgeS004G018082P01LogH1)) = q11EdgeS004G018082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 0 5 q11EdgeS004G018082P01LogH1 q11EdgeS004G018082P01LogH0 q11EdgeS004G018082P01LogH1_exact hBridge32
theorem q11EdgeS004G018082P01LogP0_exact : (q11EdgeS004G018082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P01LogP0 := by
  have hBridge1 : q11EdgeS004G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P01LogP1_exact : (q11EdgeS004G018082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P01LogP1 := by
  have hBridge1 : q11EdgeS004G018082P01LogP1 = N3.frac (1126440872270688282025) (266455545515310980916649) := rfl
  have hBridge2 : q11EdgeS004G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt4 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge8 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge10 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1126440872270688282025 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 1 * 266455545515310980916649 := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogP0 * (q11EdgeS004G018082P01LogY ^ 2)) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1126440872270688282025 : Int) * 266455545515310980916649 = (1126440872270688282025 : Int) * 266455545515310980916649 := rfl
  have hBridge19 : (q11EdgeS004G018082P01LogP0 * (q11EdgeS004G018082P01LogY ^ 2)) = q11EdgeS004G018082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 0 q11EdgeS004G018082P01LogP0 q11EdgeS004G018082P01LogP1 q11EdgeS004G018082P01LogP0_exact hBridge19
theorem q11EdgeS004G018082P01LogP2_exact : (q11EdgeS004G018082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P01LogP2 := by
  have hBridge1 : q11EdgeS004G018082P01LogP2 = N3.frac (1268869038721949072962117997625645938100625) (70998557735861961794806024790688989852285389201) := rfl
  have hBridge2 : q11EdgeS004G018082P01LogP1 = N3.frac (1126440872270688282025) (266455545515310980916649) := rfl
  have hBridge3 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt4 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge8 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge10 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge9.trans hBridge8
  have hInt11 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70998557735861961794806024790688989852285389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1126440872270688282025 : Int) * (1126440872270688282025 : Int) * (70998557735861961794806024790688989852285389201 : Int) = (1268869038721949072962117997625645938100625 : Int) * 266455545515310980916649 * 266455545515310980916649 := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogP1 * (q11EdgeS004G018082P01LogY ^ 2)) = N3.frac (1268869038721949072962117997625645938100625) (70998557735861961794806024790688989852285389201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70998557735861961794806024790688989852285389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70998557735861961794806024790688989852285389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1268869038721949072962117997625645938100625 : Int) * 70998557735861961794806024790688989852285389201 = (1268869038721949072962117997625645938100625 : Int) * 70998557735861961794806024790688989852285389201 := rfl
  have hBridge19 : (q11EdgeS004G018082P01LogP1 * (q11EdgeS004G018082P01LogY ^ 2)) = q11EdgeS004G018082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 1 q11EdgeS004G018082P01LogP1 q11EdgeS004G018082P01LogP2 q11EdgeS004G018082P01LogP1_exact hBridge19
theorem q11EdgeS004G018082P01LogP3_exact : (q11EdgeS004G018082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P01LogP3 := by
  have hBridge1 : q11EdgeS004G018082P01LogP3 = N3.frac (1429305946775222059493397416431983638759945176810377672828765625) (18917959432309401505338583132110728678631558929441080552956276705707449) := rfl
  have hBridge2 : q11EdgeS004G018082P01LogP2 = N3.frac (1268869038721949072962117997625645938100625) (70998557735861961794806024790688989852285389201) := rfl
  have hBridge3 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt4 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge8 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge10 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge9.trans hBridge8
  have hInt11 : (70998557735861961794806024790688989852285389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18917959432309401505338583132110728678631558929441080552956276705707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1268869038721949072962117997625645938100625 : Int) * (1126440872270688282025 : Int) * (18917959432309401505338583132110728678631558929441080552956276705707449 : Int) = (1429305946775222059493397416431983638759945176810377672828765625 : Int) * 70998557735861961794806024790688989852285389201 * 266455545515310980916649 := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogP2 * (q11EdgeS004G018082P01LogY ^ 2)) = N3.frac (1429305946775222059493397416431983638759945176810377672828765625) (18917959432309401505338583132110728678631558929441080552956276705707449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18917959432309401505338583132110728678631558929441080552956276705707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18917959432309401505338583132110728678631558929441080552956276705707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1429305946775222059493397416431983638759945176810377672828765625 : Int) * 18917959432309401505338583132110728678631558929441080552956276705707449 = (1429305946775222059493397416431983638759945176810377672828765625 : Int) * 18917959432309401505338583132110728678631558929441080552956276705707449 := rfl
  have hBridge19 : (q11EdgeS004G018082P01LogP2 * (q11EdgeS004G018082P01LogY ^ 2)) = q11EdgeS004G018082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 2 q11EdgeS004G018082P01LogP2 q11EdgeS004G018082P01LogP3 q11EdgeS004G018082P01LogP2_exact hBridge19
theorem q11EdgeS004G018082P01LogP4_exact : (q11EdgeS004G018082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P01LogP4 := by
  have hBridge1 : q11EdgeS004G018082P01LogP4 = N3.frac (1610028637427163095910079412130340867219032800077313765724551458758061089032625390625) (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401) := rfl
  have hBridge2 : q11EdgeS004G018082P01LogP3 = N3.frac (1429305946775222059493397416431983638759945176810377672828765625) (18917959432309401505338583132110728678631558929441080552956276705707449) := rfl
  have hBridge3 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt4 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge8 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge10 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge9.trans hBridge8
  have hInt11 : (18917959432309401505338583132110728678631558929441080552956276705707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1429305946775222059493397416431983638759945176810377672828765625 : Int) * (1126440872270688282025 : Int) * (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 : Int) = (1610028637427163095910079412130340867219032800077313765724551458758061089032625390625 : Int) * 18917959432309401505338583132110728678631558929441080552956276705707449 * 266455545515310980916649 := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogP3 * (q11EdgeS004G018082P01LogY ^ 2)) = N3.frac (1610028637427163095910079412130340867219032800077313765724551458758061089032625390625) (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610028637427163095910079412130340867219032800077313765724551458758061089032625390625 : Int) * 5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 = (1610028637427163095910079412130340867219032800077313765724551458758061089032625390625 : Int) * 5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 := rfl
  have hBridge19 : (q11EdgeS004G018082P01LogP3 * (q11EdgeS004G018082P01LogY ^ 2)) = q11EdgeS004G018082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 3 q11EdgeS004G018082P01LogP3 q11EdgeS004G018082P01LogP4 q11EdgeS004G018082P01LogP3_exact hBridge19
theorem q11EdgeS004G018082P01LogP5_exact : (q11EdgeS004G018082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P01LogP5 := by
  have hBridge1 : q11EdgeS004G018082P01LogP5 = N3.frac (1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625) (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249) := rfl
  have hBridge2 : q11EdgeS004G018082P01LogP4 = N3.frac (1610028637427163095910079412130340867219032800077313765724551458758061089032625390625) (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401) := rfl
  have hBridge3 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt4 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge8 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge10 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge9.trans hBridge8
  have hInt11 : (5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1610028637427163095910079412130340867219032800077313765724551458758061089032625390625 : Int) * (1126440872270688282025 : Int) * (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 : Int) = (1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625 : Int) * 5040795200572524418733542526590852296498457842109740687523840003906160828010800223500047418401 * 266455545515310980916649 := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogP4 * (q11EdgeS004G018082P01LogY ^ 2)) = N3.frac (1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625) (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625 : Int) * 1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 = (1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625 : Int) * 1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 := rfl
  have hBridge19 : (q11EdgeS004G018082P01LogP4 * (q11EdgeS004G018082P01LogY ^ 2)) = q11EdgeS004G018082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 4 q11EdgeS004G018082P01LogP4 q11EdgeS004G018082P01LogP5 q11EdgeS004G018082P01LogP4_exact hBridge19
theorem q11EdgeS004G018082P01LogP6_exact : (q11EdgeS004G018082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P01LogP6 := by
  have hBridge1 : q11EdgeS004G018082P01LogP6 = N3.frac (2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625) (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601) := rfl
  have hBridge2 : q11EdgeS004G018082P01LogP5 = N3.frac (1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625) (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249) := rfl
  have hBridge3 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hInt4 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge8 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge10 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge9.trans hBridge8
  have hInt11 : (1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1813602062724241320119379881090728244078327437040859613715420807433164533894107377775207561163675791015625 : Int) * (1126440872270688282025 : Int) * (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 : Int) = (2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625 : Int) * 1343147834999513425426418282804558634834889355379723950542110112479453669539397019499262272987181962838784309009858249 * 266455545515310980916649 := rfl
  have hBridge15 : (q11EdgeS004G018082P01LogP5 * (q11EdgeS004G018082P01LogY ^ 2)) = N3.frac (2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625) (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625 : Int) * 357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 = (2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625 : Int) * 357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 := rfl
  have hBridge19 : (q11EdgeS004G018082P01LogP5 * (q11EdgeS004G018082P01LogY ^ 2)) = q11EdgeS004G018082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01LogY ^ 2) 5 q11EdgeS004G018082P01LogP5 q11EdgeS004G018082P01LogP6 q11EdgeS004G018082P01LogP5_exact hBridge19
def q11EdgeS004G018082P01LogPositive : QI := ⟨((1381065978333 : Rat) / 1099511627776), ((1381065978335 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P01LogPositive_exact : logPos q11EdgeS004G018082P01LogArgument q11EdgeS004G018082P01LogK = q11EdgeS004G018082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P01LogArgument q11EdgeS004G018082P01LogK q11EdgeS004G018082P01LogDown q11EdgeS004G018082P01LogUp q11EdgeS004G018082P01LogY q11EdgeS004G018082P01LogH0 q11EdgeS004G018082P01LogP6 q11EdgeS004G018082P01LogPositive
    q11EdgeS004G018082P01LogDown_exact q11EdgeS004G018082P01LogUp_exact q11EdgeS004G018082P01LogY_exact q11EdgeS004G018082P01LogH0_exact q11EdgeS004G018082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P01LogDown = N3.frac (241315414899) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082P01LogUp = N3.frac (965261659597) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P01LogY = N3.frac (-33562492045) (516193321843) := rfl
  have hBridge7 : q11EdgeS004G018082P01LogH0 = N3.frac (932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332) (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557) := rfl
  have hBridge8 : q11EdgeS004G018082P01LogP6 = N3.frac (2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625) (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (241315414899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241315414898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (516193321843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516193321842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-33562492045 : Int) * 1 < (0 : Int) * 516193321843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33562492044 rfl
  have hBridge16 : q11EdgeS004G018082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082P01LogY) = N3.frac (33562492045) (516193321843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-33562492045) (516193321843))
  have hInt18 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-33562492045 : Int) * (932116441184396242350217709153654242141340003415484204337506850512212204280345411814493116037539306839990561171591818332 : Int) * (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 : Int) = (-31284150642265009262007073967487644184549227630272461437900728165449126281511007833876174222717174907191997297196636282754835168940 : Int) * 516193321843 * 930801449654662803820507869983559133940578323278148697725682307948261392990802134512988755180117100247277526143831766557 := rfl
  have hBridge22 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0) = N3.frac (-31284150642265009262007073967487644184549227630272461437900728165449126281511007833876174222717174907191997297196636282754835168940) (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31284150642265009262007073967487644184549227630272461437900728165449126281511007833876174222717174907191997297196636282754835168940 : Int) * (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 : Int) = (-62568301284530018524014147934975288369098455260544922875801456330898252563022015667752348445434349814383994594393272565509670337880 : Int) * 1 * 480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) = N3.frac (-62568301284530018524014147934975288369098455260544922875801456330898252563022015667752348445434349814383994594393272565509670337880) (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184740009364195399685488105230578980413513476733447568015512746074956304556305878696721292147779412379344623444660502035044942948082889178620182068768643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33562492045 : Int) * (2042915489487013914809526591619729242295418006027538336371193412737790324893173527971694034539052894126115900329102461181640625 : Int) * (184740009364195399685488105230578980413513476733447568015512746074956304556305878696721292147779412379344623444660502035044942948082889178620182068768643 : Int) = (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125 : Int) * 516193321843 * 357889189082504252876485823526766304635021579301147867166311309273519001689542124611173109503601037619409548174875073448742387022851574087601 := rfl
  have hBridge32 : ((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) = N3.frac (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125) (184740009364195399685488105230578980413513476733447568015512746074956304556305878696721292147779412379344623444660502035044942948082889178620182068768643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (516193321843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-33562492045 : Int) * (-33562492045 : Int) * (266455545515310980916649 : Int) = (1126440872270688282025 : Int) * 516193321843 * 516193321843 := rfl
  have hBridge37 : (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) = N3.frac (1126440872270688282025) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082P01LogY ^ 2) = (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogY) := pow_two q11EdgeS004G018082P01LogY
  have hBridge39 : (q11EdgeS004G018082P01LogY ^ 2) = N3.frac (1126440872270688282025) (266455545515310980916649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 266455545515310980916649 - (1126440872270688282025 : Int) * 1) * (266455545515310980916649 : Int) = (265329104643040292634624 : Int) * 1 * 266455545515310980916649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2)) = N3.frac (265329104643040292634624) (266455545515310980916649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (184740009364195399685488105230578980413513476733447568015512746074956304556305878696721292147779412379344623444660502035044942948082889178620182068768643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (266455545515310980916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (183959020937442833980459256606236354575272176696373477301370918919285482051020477606524535011713739622636953205178903549321768885205809750704753337171968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (265329104643040292634624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125 : Int) * 266455545515310980916649 * (183959020937442833980459256606236354575272176696373477301370918919285482051020477606524535011713739622636953205178903549321768885205809750704753337171968 : Int) = (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125 : Int) * 184740009364195399685488105230578980413513476733447568015512746074956304556305878696721292147779412379344623444660502035044942948082889178620182068768643 * (265329104643040292634624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))) = N3.frac (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125) (183959020937442833980459256606236354575272176696373477301370918919285482051020477606524535011713739622636953205178903549321768885205809750704753337171968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (183959020937442833980459256606236354575272176696373477301370918919285482051020477606524535011713739622636953205178903549321768885205809750704753337171968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125 : Int) * (91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 : Int) = (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125 : Int) * 1 * 183959020937442833980459256606236354575272176696373477301370918919285482051020477606524535011713739622636953205178903549321768885205809750704753337171968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2)))) = N3.frac (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125) (91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G018082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((965261659597 : Int) * 274877906944 - (241315414899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G018082P01LogUp - q11EdgeS004G018082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (965261659596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (241315414899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (965261659596 : Int) = (1 : Int) * 1099511627776 * (241315414899 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082P01LogUp - q11EdgeS004G018082P01LogDown) / q11EdgeS004G018082P01LogDown) = N3.frac (1) (965261659596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62568301284530018524014147934975288369098455260544922875801456330898252563022015667752348445434349814383994594393272565509670337880 : Int) * 91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 - (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125 : Int) * 480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551) * (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) = (-2766865226476738779214950400299799147901841770138772864815713008958579541236558534646744690761599986611848537465086373290709365371495278945750545461256395 : Int) * 480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 * 91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) = N3.frac (-2766865226476738779214950400299799147901841770138772864815713008958579541236558534646744690761599986611848537465086373290709365371495278945750545461256395) (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2766865226476738779214950400299799147901841770138772864815713008958579541236558534646744690761599986611848537465086373290709365371495278945750545461256395 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304) * (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 : Int) = (12725878282326031034328074948095509107845267558905592342071745691988077888192740081937338255775200234093113543727326946223404432399266301663488815629461424678777541796793 : Int) * 21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) + ((q11EdgeS004G018082P01LogK : Rat) * L2.lo)) = N3.frac (12725878282326031034328074948095509107845267558905592342071745691988077888192740081937338255775200234093113543727326946223404432399266301663488815629461424678777541796793) (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62568301284530018524014147934975288369098455260544922875801456330898252563022015667752348445434349814383994594393272565509670337880 : Int) * 91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 + (68565334864515185646599043921453126359593844367249017465390713082168489450105102007354566019390918000941992131543514235398734776611328125 : Int) * 480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551) * (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) = (-2766865226476707102030242994284030419143550058794394732459615339912510530727114572804618742204472588802347578860969938090344592267918524730283751027662645 : Int) * 480473492273520317898160188934137739144811291265466709534324449713507930224392630559394582566530119762370822937303797783604745004551 * 91979510468721416990229628303118177287636088348186738650685459459642741025510238803262267505856869811318476602589451774660884442602904875352376668585984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) = N3.frac (-2766865226476707102030242994284030419143550058794394732459615339912510530727114572804618742204472588802347578860969938090344592267918524730283751027662645) (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965261659596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2766865226476707102030242994284030419143550058794394732459615339912510530727114572804618742204472588802347578860969938090344592267918524730283751027662645 : Int) * 965261659596 + (1 : Int) * 21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304) * (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) = (-2766865226454695177380539757460946456796442830126807068416130433548492878450072299420614301780835149680397513702800914346981109922348608305910781255245621 : Int) * 21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 * 965261659596 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) + ((q11EdgeS004G018082P01LogUp - q11EdgeS004G018082P01LogDown) / q11EdgeS004G018082P01LogDown)) = N3.frac (-2766865226454695177380539757460946456796442830126807068416130433548492878450072299420614301780835149680397513702800914346981109922348608305910781255245621) (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2766865226454695177380539757460946456796442830126807068416130433548492878450072299420614301780835149680397513702800914346981109922348608305910781255245621 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304) * (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 : Int) = (12725878282336542242803619485008142043252374448767655937989671740375104167662756045251626078181277889531802866842671629296714040686859665120087618586277771825962294271047 : Int) * 21247266918274647324743044138020298953443936408431136628308341135177473176892865163553583793852936926414568095198163359946664306241271026206399010443362304 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) + ((q11EdgeS004G018082P01LogUp - q11EdgeS004G018082P01LogDown) / q11EdgeS004G018082P01LogDown)) + ((q11EdgeS004G018082P01LogK : Rat) * L2.hi)) = N3.frac (12725878282336542242803619485008142043252374448767655937989671740375104167662756045251626078181277889531802866842671629296714040686859665120087618586277771825962294271047) (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1381065978333 : Int) * 10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 ≤ (12725878282326031034328074948095509107845267558905592342071745691988077888192740081937338255775200234093113543727326946223404432399266301663488815629461424678777541796793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7862271359853050891245214882075983795079824874949488704986152490716012511460829658361833473244268952872967787208080941677274095825902475763995738346712902783747246522368 rfl
  have hInt115 : (12725878282326031034328074948095509107845267558905592342071745691988077888192740081937338255775200234093113543727326946223404432399266301663488815629461424678777541796793 : Int) * 1099511627776 < ((1381065978333 : Int)+1) * 10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2269215017040301295312099102804606144726129299297841306528673871501639416912919675760625840078245069198187806281643866036551276031393049885265264405287097216252753477631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) + ((q11EdgeS004G018082P01LogK : Rat) * L2.lo))) = N3.frac (1381065978333) 1099511627776 := root129_rdn_cert (1381065978333 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1381065978335 : Int)-1) * 10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 < (12725878282336542242803619485008142043252374448767655937989671740375104167662756045251626078181277889531802866842671629296714040686859665120087618586277771825962294271047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9287980923798559973481057204652555566336167158852937053481929908664702991484383816120221966776711957306068082959837881876167723708350717736958422082113951558406317801471 rfl
  have hInt119 : (12725878282336542242803619485008142043252374448767655937989671740375104167662756045251626078181277889531802866842671629296714040686859665120087618586277771825962294271047 : Int) * 1099511627776 ≤ (1381065978335 : Int) * 10131486376893352186557313984880589939805954174247330011514826362217651928373749334122459313322514022071155593489724807713825371857295525649261002752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 843505453094792213076256780228034373469787015394392958032896453552948936889365518002237346545802064765087510529886925837657648148944807912302580669886048441593682198528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) + ((q11EdgeS004G018082P01LogUp - q11EdgeS004G018082P01LogDown) / q11EdgeS004G018082P01LogDown)) + ((q11EdgeS004G018082P01LogK : Rat) * L2.hi))) = N3.frac (1381065978335) 1099511627776 := root129_rup_cert (1381065978335 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082P01LogPositive.lo = N3.frac (1381065978333) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082P01LogPositive.hi = N3.frac (1381065978335) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1381065978333 : Int) * 1099511627776 = (1381065978333 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) + ((q11EdgeS004G018082P01LogK : Rat) * L2.lo))) = q11EdgeS004G018082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1381065978335 : Int) * 1099511627776 = (1381065978335 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082P01LogY * q11EdgeS004G018082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P01LogY) * q11EdgeS004G018082P01LogP6) / ((1 : Rat) - (q11EdgeS004G018082P01LogY ^ 2))))) + ((q11EdgeS004G018082P01LogUp - q11EdgeS004G018082P01LogDown) / q11EdgeS004G018082P01LogDown)) + ((q11EdgeS004G018082P01LogK : Rat) * L2.hi))) = q11EdgeS004G018082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082P01LogValue : QI := ⟨((1381065978333 : Rat) / 1099511627776), ((1381065978335 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P01LogValue_exact : logI q11EdgeS004G018082P01LogArgument = q11EdgeS004G018082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P01LogArgument q11EdgeS004G018082P01LogK q11EdgeS004G018082P01LogPositive q11EdgeS004G018082P01LogValue q11EdgeS004G018082P01LogK_exact q11EdgeS004G018082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P01LogArgument = N3.frac (1785125950207788568410657743002832264483729) (508350953284023132828197762702056506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (508350953284023132828197762702056506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508350953284023132828197762702056506249999 rfl
  have hInt7 : (0 : Int) * 508350953284023132828197762702056506250000 < (1785125950207788568410657743002832264483729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785125950207788568410657743002832264483728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P01LogPositive.lo = N3.frac (1381065978333) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082P01LogPositive.hi = N3.frac (1381065978335) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082P01LogValue.lo = N3.frac (1381065978333) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082P01LogValue.hi = N3.frac (1381065978335) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1381065978333 : Int) * 1099511627776 = (1381065978333 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082P01LogPositive.lo = q11EdgeS004G018082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1381065978335 : Int) * 1099511627776 = (1381065978335 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082P01LogPositive.hi = q11EdgeS004G018082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P01AtanMagnitude : Rat := ((1223414046717636189527 : Rat) / 537013985387500000000)
def q11EdgeS004G018082P01AtanReduced : Rat := ((537013985387500000000 : Rat) / 1223414046717636189527)
def q11EdgeS004G018082P01AtanRatio : Rat := ((-149386075942636189527 : Rat) / 2983842078822772379054)
def q11EdgeS004G018082P01AtanDown : Rat := ((-27523528925 : Rat) / 549755813888)
def q11EdgeS004G018082P01AtanUp : Rat := ((-55047057849 : Rat) / 1099511627776)
def q11EdgeS004G018082P01AtanIndex : Nat := 2
theorem q11EdgeS004G018082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P01AtanArgument = q11EdgeS004G018082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P01AtanArgument = N3.frac (1223414046717636189527) (537013985387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt5 : (0 : Int) * 537013985387500000000 ≤ (1223414046717636189527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223414046717636189527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P01AtanMagnitude = N3.frac (1223414046717636189527) (537013985387500000000) := rfl
  have hInt8 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223414046717636189527 : Int) * 537013985387500000000 = (1223414046717636189527 : Int) * 537013985387500000000 := rfl
  have hBridge11 : q11EdgeS004G018082P01AtanArgument = q11EdgeS004G018082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P01AtanMagnitude = q11EdgeS004G018082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P01AtanMagnitude = N3.frac (1223414046717636189527) (537013985387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt5 : (1 : Int) * 537013985387500000000 < (1223414046717636189527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686400061330136189526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 537013985387500000000 * (1223414046717636189527 : Int) = (537013985387500000000 : Int) * 1 * (1223414046717636189527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P01AtanMagnitude) = N3.frac (537013985387500000000) (1223414046717636189527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P01AtanReduced = N3.frac (537013985387500000000) (1223414046717636189527) := rfl
  have hInt14 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (537013985387500000000 : Int) * 1223414046717636189527 = (537013985387500000000 : Int) * 1223414046717636189527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P01AtanMagnitude) = q11EdgeS004G018082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P01AtanIndex_exact : atIdx q11EdgeS004G018082P01AtanReduced = q11EdgeS004G018082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P01AtanReduced = N3.frac (537013985387500000000) (1223414046717636189527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1223414046717636189527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223414046717636189526 rfl
  have hInt12 : (1 : Int) * 1223414046717636189527 ≤ (537013985387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3072697836382363810473 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1223414046717636189527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223414046717636189526 rfl
  have hInt24 : (3 : Int) * 1223414046717636189527 ≤ (537013985387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 625869742947091431419 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1223414046717636189527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223414046717636189526 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (537013985387500000000 : Int) * 8 < (5 : Int) * 1223414046717636189527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1820958350488180947634 rfl
  have hBridge37 : q11EdgeS004G018082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G018082P01AtanIndex]
theorem q11EdgeS004G018082P01AtanRatio_exact : (q11EdgeS004G018082P01AtanReduced - (q11EdgeS004G018082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P01AtanReduced * ((q11EdgeS004G018082P01AtanIndex : Rat) / 4)) = q11EdgeS004G018082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P01AtanReduced = N3.frac (537013985387500000000) (1223414046717636189527) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G018082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2446828093435272379054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((537013985387500000000 : Int) * 2 - (1 : Int) * 1223414046717636189527) * (2446828093435272379054 : Int) = (-149386075942636189527 : Int) * 1223414046717636189527 * 2 := rfl
  have hBridge16 : (q11EdgeS004G018082P01AtanReduced - ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-149386075942636189527) (2446828093435272379054) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (537013985387500000000 : Int) * (1 : Int) * (1223414046717636189527 : Int) = (268506992693750000000 : Int) * 1223414046717636189527 * 2 := rfl
  have hBridge22 : (q11EdgeS004G018082P01AtanReduced * ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (1223414046717636189527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1223414046717636189527 + (268506992693750000000 : Int) * 1) * (1223414046717636189527 : Int) = (1491921039411386189527 : Int) * 1 * 1223414046717636189527 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P01AtanReduced * ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1491921039411386189527) (1223414046717636189527) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2446828093435272379054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1223414046717636189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2983842078822772379054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1491921039411386189527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-149386075942636189527 : Int) * 1223414046717636189527 * (2983842078822772379054 : Int) = (-149386075942636189527 : Int) * 2446828093435272379054 * (1491921039411386189527 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P01AtanReduced - ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P01AtanReduced * ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-149386075942636189527) (2983842078822772379054) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P01AtanRatio = N3.frac (-149386075942636189527) (2983842078822772379054) := rfl
  have hInt35 : (2983842078822772379054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2983842078822772379054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-149386075942636189527 : Int) * 2983842078822772379054 = (-149386075942636189527 : Int) * 2983842078822772379054 := rfl
  have hBridge38 : ((q11EdgeS004G018082P01AtanReduced - ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P01AtanReduced * ((q11EdgeS004G018082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P01AtanDown_exact : rdn q11EdgeS004G018082P01AtanRatio = q11EdgeS004G018082P01AtanDown := by
  have hBridge1 : q11EdgeS004G018082P01AtanRatio = N3.frac (-149386075942636189527) (2983842078822772379054) := rfl
  have hInt2 : 0 < (2983842078822772379054 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-55047057850 : Int) * 2983842078822772379054 ≤ (-149386075942636189527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1464340699769852771948 rfl
  have hInt4 : (-149386075942636189527 : Int) * 1099511627776 < ((-55047057850 : Int)+1) * 2983842078822772379054 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1519501379052919607105 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P01AtanRatio) = N3.frac (-55047057850) 1099511627776 := root129_rdn_cert (-55047057850 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55047057850 : Int) * 549755813888 = (-27523528925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P01AtanRatio) = q11EdgeS004G018082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P01AtanUp_exact : rup q11EdgeS004G018082P01AtanRatio = q11EdgeS004G018082P01AtanUp := by
  have hBridge1 : q11EdgeS004G018082P01AtanRatio = N3.frac (-149386075942636189527) (2983842078822772379054) := rfl
  have hInt2 : 0 < (2983842078822772379054 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-55047057849 : Int)-1) * 2983842078822772379054 < (-149386075942636189527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464340699769852771947 rfl
  have hInt4 : (-149386075942636189527 : Int) * 1099511627776 ≤ (-55047057849 : Int) * 2983842078822772379054 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1519501379052919607106 rfl
  have hBridge5 : (rup q11EdgeS004G018082P01AtanRatio) = N3.frac (-55047057849) 1099511627776 := root129_rup_cert (-55047057849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P01AtanUp = N3.frac (-55047057849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55047057849 : Int) * 1099511627776 = (-55047057849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P01AtanRatio) = q11EdgeS004G018082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P01AtanH0 : Rat := ((1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G018082P01AtanH1 : Rat := ((1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G018082P01AtanH2 : Rat := ((19097454973976752409332186484773483656282567780578303130835961626033176637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G018082P01AtanH3 : Rat := ((9025448090895520517522598365082138375558665149039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G018082P01AtanH4 : Rat := ((3317728102139862425541359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G018082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P01AtanP1 : Rat := ((757544644485311655625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G018082P01AtanP2 : Rat := ((573873888388377227014509848085478594140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G018082P01AtanP3 : Rat := ((434735090758576647070133860751866213440111104605384142822265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G018082P01AtanP4 : Rat := ((329331239773995642705787668333686032447978381411852437917524908806257690582275390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G018082P01AtanP5 : Rat := ((249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G018082P01AtanP6 : Rat := ((188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G018082P01AtanH6_exact : hsum (-q11EdgeS004G018082P01AtanDown ^ 2) 6 0 = q11EdgeS004G018082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge8 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (-757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P01AtanH5_exact : hsum (-q11EdgeS004G018082P01AtanDown ^ 2) 5 1 = q11EdgeS004G018082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge8 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (-757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-757544644485311655625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH6)) = q11EdgeS004G018082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P01AtanDown ^ 2) 5 0 q11EdgeS004G018082P01AtanH6 q11EdgeS004G018082P01AtanH5 q11EdgeS004G018082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b4216bc094fc12c8 : q11EdgeS004G018082P01AtanH4 = N3.frac (3317728102139862425541359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanH4_exact : hsum (-q11EdgeS004G018082P01AtanDown ^ 2) 4 2 = q11EdgeS004G018082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge8 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (-757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P01AtanH4 = N3.frac (3317728102139862425541359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b4216bc094fc12c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-757544644485311655625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-757544644485311655625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH5) = N3.frac (-757544644485311655625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-757544644485311655625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317728102139862425541359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH5)) = N3.frac (3317728102139862425541359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317728102139862425541359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317728102139862425541359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH5)) = q11EdgeS004G018082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P01AtanDown ^ 2) 4 1 q11EdgeS004G018082P01AtanH5 q11EdgeS004G018082P01AtanH4 q11EdgeS004G018082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e9c5d9c7abd6dfa : q11EdgeS004G018082P01AtanH3 = N3.frac (9025448090895520517522598365082138375558665149039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanH3_exact : hsum (-q11EdgeS004G018082P01AtanDown ^ 2) 3 3 = q11EdgeS004G018082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge8 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (-757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P01AtanH3 = N3.frac (9025448090895520517522598365082138375558665149039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e9c5d9c7abd6dfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P01AtanH4 = N3.frac (3317728102139862425541359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b4216bc094fc12c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-757544644485311655625 : Int) * (3317728102139862425541359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2513327155634469837528791049980401223202494375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH4) = N3.frac (-2513327155634469837528791049980401223202494375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2513327155634469837528791049980401223202494375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9025448090895520517522598365082138375558665149039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH4)) = N3.frac (9025448090895520517522598365082138375558665149039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9025448090895520517522598365082138375558665149039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9025448090895520517522598365082138375558665149039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH4)) = q11EdgeS004G018082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P01AtanDown ^ 2) 3 2 q11EdgeS004G018082P01AtanH4 q11EdgeS004G018082P01AtanH3 q11EdgeS004G018082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2a605f56bde62b5 : q11EdgeS004G018082P01AtanH2 = N3.frac (19097454973976752409332186484773483656282567780578303130835961626033176637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanH2_exact : hsum (-q11EdgeS004G018082P01AtanDown ^ 2) 2 4 = q11EdgeS004G018082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge8 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (-757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P01AtanH2 = N3.frac (19097454973976752409332186484773483656282567780578303130835961626033176637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d2a605f56bde62b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P01AtanH3 = N3.frac (9025448090895520517522598365082138375558665149039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e9c5d9c7abd6dfa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-757544644485311655625 : Int) * (9025448090895520517522598365082138375558665149039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6837179865338081887391353091686179582381258055601680014911104467694375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH3) = N3.frac (-6837179865338081887391353091686179582381258055601680014911104467694375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6837179865338081887391353091686179582381258055601680014911104467694375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19097454973976752409332186484773483656282567780578303130835961626033176637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH3)) = N3.frac (19097454973976752409332186484773483656282567780578303130835961626033176637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19097454973976752409332186484773483656282567780578303130835961626033176637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19097454973976752409332186484773483656282567780578303130835961626033176637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH3)) = q11EdgeS004G018082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P01AtanDown ^ 2) 2 3 q11EdgeS004G018082P01AtanH3 q11EdgeS004G018082P01AtanH2 q11EdgeS004G018082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02acee48cc0c3966 : q11EdgeS004G018082P01AtanH1 = N3.frac (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanH1_exact : hsum (-q11EdgeS004G018082P01AtanDown ^ 2) 1 5 = q11EdgeS004G018082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge8 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (-757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P01AtanH1 = N3.frac (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02acee48cc0c3966
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P01AtanH2 = N3.frac (19097454973976752409332186484773483656282567780578303130835961626033176637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d2a605f56bde62b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-757544644485311655625 : Int) * (19097454973976752409332186484773483656282567780578303130835961626033176637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2893434947767093131969648498076610244113012875814686432358390396954017090936882056576107926625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH2) = N3.frac (-2893434947767093131969648498076610244113012875814686432358390396954017090936882056576107926625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2893434947767093131969648498076610244113012875814686432358390396954017090936882056576107926625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH2)) = N3.frac (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH2)) = q11EdgeS004G018082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P01AtanDown ^ 2) 1 4 q11EdgeS004G018082P01AtanH2 q11EdgeS004G018082P01AtanH1 q11EdgeS004G018082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de6dafba380fe5b0 : q11EdgeS004G018082P01AtanH0 = N3.frac (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanH0_exact : hsum (-q11EdgeS004G018082P01AtanDown ^ 2) 0 6 = q11EdgeS004G018082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge8 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (-757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P01AtanH0 = N3.frac (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de6dafba380fe5b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P01AtanH1 = N3.frac (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02acee48cc0c3966
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-757544644485311655625 : Int) * (1924501116996491614029163219178355180666921145969446211449542435411377063593937989253206087707551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1457895514486692412340437029011282726776680766993255658151446584739565901668225145320820789849106402171524536624124375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH1) = N3.frac (-1457895514486692412340437029011282726776680766993255658151446584739565901668225145320820789849106402171524536624124375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1457895514486692412340437029011282726776680766993255658151446584739565901668225145320820789849106402171524536624124375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH1)) = N3.frac (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P01AtanDown ^ 2)) * q11EdgeS004G018082P01AtanH1)) = q11EdgeS004G018082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P01AtanDown ^ 2) 0 5 q11EdgeS004G018082P01AtanH1 q11EdgeS004G018082P01AtanH0 q11EdgeS004G018082P01AtanH1_exact hBridge33
theorem q11EdgeS004G018082P01AtanP0_exact : (q11EdgeS004G018082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7671815aa846c47f : q11EdgeS004G018082P01AtanP1 = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanP1_exact : (q11EdgeS004G018082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P01AtanP1 = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7671815aa846c47f
  have hBridge2 : q11EdgeS004G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge10 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (757544644485311655625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01AtanP0 * (q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (757544644485311655625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (757544644485311655625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P01AtanP0 * (q11EdgeS004G018082P01AtanDown ^ 2)) = q11EdgeS004G018082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01AtanDown ^ 2) 0 q11EdgeS004G018082P01AtanP0 q11EdgeS004G018082P01AtanP1 q11EdgeS004G018082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d356c7d93a1c99b1 : q11EdgeS004G018082P01AtanP2 = N3.frac (573873888388377227014509848085478594140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanP2_exact : (q11EdgeS004G018082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P01AtanP2 = N3.frac (573873888388377227014509848085478594140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d356c7d93a1c99b1
  have hBridge2 : q11EdgeS004G018082P01AtanP1 = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7671815aa846c47f
  have hBridge3 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge10 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (757544644485311655625 : Int) * (757544644485311655625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (573873888388377227014509848085478594140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01AtanP1 * (q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (573873888388377227014509848085478594140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (573873888388377227014509848085478594140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (573873888388377227014509848085478594140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P01AtanP1 * (q11EdgeS004G018082P01AtanDown ^ 2)) = q11EdgeS004G018082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01AtanDown ^ 2) 1 q11EdgeS004G018082P01AtanP1 q11EdgeS004G018082P01AtanP2 q11EdgeS004G018082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dddcb75995e2df16 : q11EdgeS004G018082P01AtanP3 = N3.frac (434735090758576647070133860751866213440111104605384142822265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanP3_exact : (q11EdgeS004G018082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P01AtanP3 = N3.frac (434735090758576647070133860751866213440111104605384142822265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dddcb75995e2df16
  have hBridge2 : q11EdgeS004G018082P01AtanP2 = N3.frac (573873888388377227014509848085478594140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d356c7d93a1c99b1
  have hBridge3 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge10 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (573873888388377227014509848085478594140625 : Int) * (757544644485311655625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (434735090758576647070133860751866213440111104605384142822265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01AtanP2 * (q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (434735090758576647070133860751866213440111104605384142822265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434735090758576647070133860751866213440111104605384142822265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (434735090758576647070133860751866213440111104605384142822265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P01AtanP2 * (q11EdgeS004G018082P01AtanDown ^ 2)) = q11EdgeS004G018082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01AtanDown ^ 2) 2 q11EdgeS004G018082P01AtanP2 q11EdgeS004G018082P01AtanP3 q11EdgeS004G018082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7a201aa269a9289b : q11EdgeS004G018082P01AtanP4 = N3.frac (329331239773995642705787668333686032447978381411852437917524908806257690582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanP4_exact : (q11EdgeS004G018082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P01AtanP4 = N3.frac (329331239773995642705787668333686032447978381411852437917524908806257690582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a201aa269a9289b
  have hBridge2 : q11EdgeS004G018082P01AtanP3 = N3.frac (434735090758576647070133860751866213440111104605384142822265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dddcb75995e2df16
  have hBridge3 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge10 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434735090758576647070133860751866213440111104605384142822265625 : Int) * (757544644485311655625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (329331239773995642705787668333686032447978381411852437917524908806257690582275390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01AtanP3 * (q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (329331239773995642705787668333686032447978381411852437917524908806257690582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329331239773995642705787668333686032447978381411852437917524908806257690582275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (329331239773995642705787668333686032447978381411852437917524908806257690582275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P01AtanP3 * (q11EdgeS004G018082P01AtanDown ^ 2)) = q11EdgeS004G018082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01AtanDown ^ 2) 3 q11EdgeS004G018082P01AtanP3 q11EdgeS004G018082P01AtanP4 q11EdgeS004G018082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d3477c9a0387110 : q11EdgeS004G018082P01AtanP5 = N3.frac (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanP5_exact : (q11EdgeS004G018082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P01AtanP5 = N3.frac (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d3477c9a0387110
  have hBridge2 : q11EdgeS004G018082P01AtanP4 = N3.frac (329331239773995642705787668333686032447978381411852437917524908806257690582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a201aa269a9289b
  have hBridge3 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge10 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329331239773995642705787668333686032447978381411852437917524908806257690582275390625 : Int) * (757544644485311655625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01AtanP4 * (q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P01AtanP4 * (q11EdgeS004G018082P01AtanDown ^ 2)) = q11EdgeS004G018082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01AtanDown ^ 2) 4 q11EdgeS004G018082P01AtanP4 q11EdgeS004G018082P01AtanP5 q11EdgeS004G018082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7606f26b3a5b2bf7 : q11EdgeS004G018082P01AtanP6 = N3.frac (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanP6_exact : (q11EdgeS004G018082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P01AtanP6 = N3.frac (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7606f26b3a5b2bf7
  have hBridge2 : q11EdgeS004G018082P01AtanP5 = N3.frac (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d3477c9a0387110
  have hBridge3 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27523528925 : Int) * (-27523528925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757544644485311655625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P01AtanDown ^ 2) = (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanDown) := pow_two q11EdgeS004G018082P01AtanDown
  have hBridge10 : (q11EdgeS004G018082P01AtanDown ^ 2) = N3.frac (757544644485311655625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249483116952498458834858792130514026747305784832603832429957340046715487879354025677849602603912353515625 : Int) * (757544644485311655625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P01AtanP5 * (q11EdgeS004G018082P01AtanDown ^ 2)) = N3.frac (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P01AtanP5 * (q11EdgeS004G018082P01AtanDown ^ 2)) = q11EdgeS004G018082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P01AtanDown ^ 2) 5 q11EdgeS004G018082P01AtanP5 q11EdgeS004G018082P01AtanP6 q11EdgeS004G018082P01AtanP5_exact hBridge19
def q11EdgeS004G018082P01AtanSeries : QI := ⟨((-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825 : Rat) / (9009 * 2 ^ 507)), ((-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G018082P01AtanShifted : QI := ⟨((744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G018082P01AtanPositive : QI := ⟨((416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103 : Rat) / (859165191650390625 * 2 ^ 507)), ((2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G018082P01AtanValue : QI := ⟨((318081005969 : Rat) / 274877906944), ((636162011939 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ca7f82db063ba3f2 : q11EdgeS004G018082P01AtanSeries.lo = N3.frac (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69b5dd50501e0d30 : q11EdgeS004G018082P01AtanSeries.hi = N3.frac (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanSeries_exact : atser q11EdgeS004G018082P01AtanRatio = q11EdgeS004G018082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P01AtanRatio q11EdgeS004G018082P01AtanDown q11EdgeS004G018082P01AtanUp q11EdgeS004G018082P01AtanH0 q11EdgeS004G018082P01AtanP6 q11EdgeS004G018082P01AtanSeries
    q11EdgeS004G018082P01AtanDown_exact q11EdgeS004G018082P01AtanUp_exact q11EdgeS004G018082P01AtanH0_exact q11EdgeS004G018082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P01AtanDown = N3.frac (-27523528925) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082P01AtanUp = N3.frac (-55047057849) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P01AtanH0 = N3.frac (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de6dafba380fe5b0
  have hBridge7 : q11EdgeS004G018082P01AtanP6 = N3.frac (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7606f26b3a5b2bf7
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27523528925 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27523528924 rfl
  have hBridge11 : q11EdgeS004G018082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-27523528925 : Int) * (1746099883308001249610659549492558276756119915356690234958691262480366686107776059892124716146806672098884040089463778857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-48058830644166897077595133098785896802545221661088415374150585143023139729693770051863427004574047985896625337623215905110442938725 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanH0) = N3.frac (-48058830644166897077595133098785896802545221661088415374150585143023139729693770051863427004574047985896625337623215905110442938725) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G018082P01AtanDown) = N3.frac (27523528925) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27523528925) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27523528925 : Int) * (188994599136867874447304290012186478801241722133175973776438667497178691181044168598152358347348210380649304449558258056640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5201798316012362976253648014427003151779875865049281616350851148347055062615111586113823136530203665458786391298547919094562530517578125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G018082P01AtanDown) * q11EdgeS004G018082P01AtanP6) = N3.frac (5201798316012362976253648014427003151779875865049281616350851148347055062615111586113823136530203665458786391298547919094562530517578125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5201798316012362976253648014427003151779875865049281616350851148347055062615111586113823136530203665458786391298547919094562530517578125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5201798316012362976253648014427003151779875865049281616350851148347055062615111586113823136530203665458786391298547919094562530517578125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G018082P01AtanDown) * q11EdgeS004G018082P01AtanP6) / (13 : Rat)) = N3.frac (5201798316012362976253648014427003151779875865049281616350851148347055062615111586113823136530203665458786391298547919094562530517578125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-48058830644166897077595133098785896802545221661088415374150585143023139729693770051863427004574047985896625337623215905110442938725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5201798316012362976253648014427003151779875865049281616350851148347055062615111586113823136530203665458786391298547919094562530517578125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanH0) - (((-q11EdgeS004G018082P01AtanDown) * q11EdgeS004G018082P01AtanP6) / (13 : Rat))) = N3.frac (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-48058830644166897077595133098785896802545221661088415374150585143023139729693770051863427004574047985896625337623215905110442938725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5201798316012362976253648014427003151779875865049281616350851148347055062615111586113823136530203665458786391298547919094562530517578125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-188823573985215396269916663345231307237820566804621318506085914320165409921612193336667771118051408320000429132659118213137235234906770870919258777821322575 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanH0) + (((-q11EdgeS004G018082P01AtanDown) * q11EdgeS004G018082P01AtanP6) / (13 : Rat))) = N3.frac (-188823573985215396269916663345231307237820566804621318506085914320165409921612193336667771118051408320000429132659118213137235234906770870919258777821322575) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-55047057849 : Int) * 549755813888 - (-27523528925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G018082P01AtanUp - q11EdgeS004G018082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-188823573985215396269916663345231307237820566804621318506085914320165409921612193336667771118051408320000429132659118213137235234906770870919258777821322575 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanH0) + (((-q11EdgeS004G018082P01AtanDown) * q11EdgeS004G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P01AtanUp - q11EdgeS004G018082P01AtanDown)) = N3.frac (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G018082P01AtanSeries.lo = N3.frac (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca7f82db063ba3f2
  have hBridge53 : q11EdgeS004G018082P01AtanSeries.hi = N3.frac (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69b5dd50501e0d30
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanH0) - (((-q11EdgeS004G018082P01AtanDown) * q11EdgeS004G018082P01AtanP6) / (13 : Rat))) = q11EdgeS004G018082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G018082P01AtanDown * q11EdgeS004G018082P01AtanH0) + (((-q11EdgeS004G018082P01AtanDown) * q11EdgeS004G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P01AtanUp - q11EdgeS004G018082P01AtanDown)) = q11EdgeS004G018082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0b73b7c2a6166629 : q11EdgeS004G018082P01AtanShifted.lo = N3.frac (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_833a5f2691ab293b : q11EdgeS004G018082P01AtanShifted.hi = N3.frac (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanShifted_exact : atanS q11EdgeS004G018082P01AtanReduced = q11EdgeS004G018082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P01AtanReduced q11EdgeS004G018082P01AtanRatio q11EdgeS004G018082P01AtanIndex q11EdgeS004G018082P01AtanSeries q11EdgeS004G018082P01AtanShifted
    q11EdgeS004G018082P01AtanIndex_exact q11EdgeS004G018082P01AtanRatio_exact q11EdgeS004G018082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P01AtanSeries.lo = N3.frac (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca7f82db063ba3f2
  have hBridge9 : q11EdgeS004G018082P01AtanSeries.hi = N3.frac (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69b5dd50501e0d30
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-188823573985215403479609129338366392325376714800447686872993863278469730183891884945686087902596066673759296363521398539015173574694186735982926075184603825 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G018082P01AtanSeries.lo) = N3.frac (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-188823573981782311224775455580031501397585381837764736393382212525964952762278090065790419009694006259148500523262282175237729343101950215048322722850086223 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G018082P01AtanSeries.hi) = N3.frac (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P01AtanShifted.lo = N3.frac (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b73b7c2a6166629
  have hBridge21 : q11EdgeS004G018082P01AtanShifted.hi = N3.frac (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_833a5f2691ab293b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G018082P01AtanSeries.lo) = q11EdgeS004G018082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G018082P01AtanSeries.hi) = q11EdgeS004G018082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bd933b8f1473861c : q11EdgeS004G018082P01AtanPositive.lo = N3.frac (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58813bf52d5708b1 : q11EdgeS004G018082P01AtanPositive.hi = N3.frac (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P01AtanPositive_exact : atanP q11EdgeS004G018082P01AtanMagnitude = q11EdgeS004G018082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P01AtanMagnitude q11EdgeS004G018082P01AtanReduced q11EdgeS004G018082P01AtanShifted q11EdgeS004G018082P01AtanPositive
    q11EdgeS004G018082P01AtanReduced_exact q11EdgeS004G018082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P01AtanMagnitude = N3.frac (1223414046717636189527) (537013985387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt7 : (1 : Int) * 537013985387500000000 < (1223414046717636189527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686400061330136189526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P01AtanShifted.lo = N3.frac (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b73b7c2a6166629
  have hBridge24 : q11EdgeS004G018082P01AtanShifted.hi = N3.frac (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_833a5f2691ab293b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (148898592332960073863183529916146748760233188270211323376801067155813378005306699921033728074067617387974567762930487474534786063456542925157206205738039128993719488960993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P01AtanShifted.hi) = N3.frac (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (744492961663163343359473676666700072079955088400026319558304301251677635614008307684125977858277109153368308616667304490362918281356229243735028406965628977998233876381339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P01AtanShifted.lo) = N3.frac (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P01AtanPositive.lo = N3.frac (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd933b8f1473861c
  have hBridge46 : q11EdgeS004G018082P01AtanPositive.hi = N3.frac (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58813bf52d5708b1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P01AtanShifted.hi) = q11EdgeS004G018082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P01AtanShifted.lo) = q11EdgeS004G018082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P01AtanValue_exact : atanI q11EdgeS004G018082P01AtanArgument = q11EdgeS004G018082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P01AtanArgument q11EdgeS004G018082P01AtanMagnitude q11EdgeS004G018082P01AtanPositive q11EdgeS004G018082P01AtanValue
    q11EdgeS004G018082P01AtanMagnitude_exact q11EdgeS004G018082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P01AtanArgument = N3.frac (1223414046717636189527) (537013985387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt7 : (0 : Int) * 537013985387500000000 ≤ (1223414046717636189527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223414046717636189527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P01AtanPositive.lo = N3.frac (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd933b8f1473861c
  have hBridge10 : q11EdgeS004G018082P01AtanPositive.hi = N3.frac (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58813bf52d5708b1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1272324023876 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214666944961343158804949601376984943709955879323327483423443768212508054382689838278648146752288403888928577789518618580537793747832827266579475620949433553964986875772928 rfl
  have hInt13 : (416564615148985651966234649475098330754645542538673602352881118553967314235530742769606065570949163654180628184282722838214950642103322685367788227333614780759330309187103 : Int) * 1099511627776 < ((1272324023876 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145318113468055548555265559496059987470704865217712197832110088418083612753659198158648975583698785463761096738132610419975368657219437211172437282525766446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P01AtanPositive.lo) = N3.frac (1272324023876) 1099511627776 := root129_rdn_cert (1272324023876 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1272324023878 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1073338516636192131695954778345775744379054541887097943414953681913701716552535701260651380462821844301022580913254423303717059412499078391671248973383216577758799956279295 rfl
  have hInt17 : (2082823075746565285796616846750260293178443944666224432369623145910751817621567752184837782045215521968340099177798426807203007109634379533902772818518947182710812936946021 : Int) * 1099511627776 ≤ (1272324023878 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 726586775510801405105121026019448911524249180818100462862815601239256619129209480925834231217114102462425791725001721698848752612762243997088315543992783422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G018082P01AtanPositive.hi) = N3.frac (1272324023878) 1099511627776 := root129_rup_cert (1272324023878 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P01AtanValue.lo = N3.frac (318081005969) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G018082P01AtanValue.hi = N3.frac (636162011939) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272324023876 : Int) * 274877906944 = (318081005969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P01AtanPositive.lo) = q11EdgeS004G018082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1272324023878 : Int) * 549755813888 = (636162011939 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P01AtanPositive.hi) = q11EdgeS004G018082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P01 : EV := ⟨⟨((256534123527 : Rat) / 1099511627776), ((256534123531 : Rat) / 1099511627776)⟩, ⟨((1381065978333 : Rat) / 2199023255552), ((1381065978335 : Rat) / 2199023255552)⟩, ⟨((318081005969 : Rat) / 274877906944), ((636162011939 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G018082P01AtU_exact : edge q11EdgeS004G018082P01U q11EdgeS004G018082Y = q11EdgeS004G018082P01 := by
  refine q11Edge082_exact q11EdgeS004G018082P01U q11EdgeS004G018082Y q11EdgeS004G018082P01LogArgument q11EdgeS004G018082P01AtanArgument q11EdgeS004G018082P01LogValue q11EdgeS004G018082P01AtanValue q11EdgeS004G018082P01
    q11EdgeS004G018082P01LogArgument_exact q11EdgeS004G018082P01AtanArgument_exact q11EdgeS004G018082P01LogValue_exact q11EdgeS004G018082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P01U = N3.frac (1223414046717636189527) (712987344406633302500) := rfl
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
  have hInt17 : 0 < (712987344406633302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712987344406633302499 rfl
  have hInt18 : (0 : Int) * 712987344406633302500 ≤ (1223414046717636189527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223414046717636189527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P01LogValue.lo = N3.frac (1381065978333) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082P01LogValue.hi = N3.frac (1381065978335) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1381065978333 : Int) * (2199023255552 : Int) = (1381065978333 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.lo) = N3.frac (1381065978333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1381065978335 : Int) * (2199023255552 : Int) = (1381065978335 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.hi) = N3.frac (1381065978335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P01AtanValue.lo = N3.frac (318081005969) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G018082P01AtanValue.hi = N3.frac (636162011939) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1381065978333 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-817957277219 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.lo) - (1 : Rat)) = N3.frac (-817957277219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1223414046717636189527 : Int) * (-817957277219 : Int) * (1567875751264449822567411220480000 : Int) = (-1000700422564636161693323163485413 : Int) * 712987344406633302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1000700422564636161693323163485413) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (318081005969 : Int) * (1224902930675351423880790016 : Int) = (1067587179321736664237421875 : Int) * 285194937762653321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.lo) = N3.frac (1067587179321736664237421875) (1224902930675351423880790016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1000700422564636161693323163485413 : Int) * 1224902930675351423880790016 + (1067587179321736664237421875 : Int) * 1567875751264449822567411220480000) * (1567875751264449822567411220480000 : Int) = (365811166967186768530576836514587 : Int) * 1567875751264449822567411220480000 * 1224902930675351423880790016 := rfl
  have hBridge57 : ((q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.lo)) = N3.frac (365811166967186768530576836514587) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1381065978335 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-817957277217 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.hi) - (1 : Rat)) = N3.frac (-817957277217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1223414046717636189527 : Int) * (-817957277217 : Int) * (1567875751264449822567411220480000 : Int) = (-1000700422562189333599887891106359 : Int) * 712987344406633302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1000700422562189333599887891106359) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (636162011939 : Int) * (2449805861350702847761580032 : Int) = (2135174358646829665883515625 : Int) * 285194937762653321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.hi) = N3.frac (2135174358646829665883515625) (2449805861350702847761580032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1000700422562189333599887891106359 : Int) * 2449805861350702847761580032 + (2135174358646829665883515625 : Int) * 1567875751264449822567411220480000) * (1567875751264449822567411220480000 : Int) = (365811166971781652565562108893641 : Int) * 1567875751264449822567411220480000 * 2449805861350702847761580032 := rfl
  have hBridge77 : ((q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.hi)) = N3.frac (365811166971781652565562108893641) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1567875751264449822567411220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (256534123527 : Int) * 1567875751264449822567411220480000 ≤ (365811166967186768530576836514587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 867347820262366825172034505408512 rfl
  have hInt80 : (365811166967186768530576836514587 : Int) * 1099511627776 < ((256534123527 : Int)+1) * 1567875751264449822567411220480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700527931002082997395376715071487 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.lo))) = N3.frac (256534123527) 1099511627776 := root129_rdn_cert (256534123527 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1567875751264449822567411220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((256534123531 : Int)-1) * 1567875751264449822567411220480000 < (365811166971781652565562108893641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215848991217629123150196470972415 rfl
  have hInt84 : (365811166971781652565562108893641 : Int) * 1099511627776 ≤ (256534123531 : Int) * 1567875751264449822567411220480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352026760046820699417214749507584 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.hi))) = N3.frac (256534123531) 1099511627776 := root129_rup_cert (256534123531 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P01.g.lo = N3.frac (256534123527) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (256534123527 : Int) * 1099511627776 = (256534123527 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.lo))) = q11EdgeS004G018082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P01.g.hi = N3.frac (256534123531) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (256534123531 : Int) * 1099511627776 = (256534123531 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P01AtanValue.hi))) = q11EdgeS004G018082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P01.l.lo = N3.frac (1381065978333) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1381065978333 : Int) * 2199023255552 = (1381065978333 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.lo) = q11EdgeS004G018082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P01.l.hi = N3.frac (1381065978335) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1381065978335 : Int) * 2199023255552 = (1381065978335 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P01LogValue.hi) = q11EdgeS004G018082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P01.a.lo = N3.frac (318081005969) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (318081005969 : Int) * 274877906944 = (318081005969 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G018082P01AtanValue.lo = q11EdgeS004G018082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P01.a.hi = N3.frac (636162011939) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (636162011939 : Int) * 549755813888 = (636162011939 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G018082P01AtanValue.hi = q11EdgeS004G018082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P01_exact : edge (q11EdgeS004G018082X - pinnedEdge 1) q11EdgeS004G018082Y = q11EdgeS004G018082P01 := by
  rw [q11EdgeS004G018082P01U_exact]
  exact q11EdgeS004G018082P01AtU_exact

end Li2Lean.P0.Q11Data
end
