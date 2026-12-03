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
def q11EdgeS004G018082P05U : Rat := ((866920374514319538277 : Rat) / 712987344406633302500)
def q11EdgeS004G018082P05LogArgument : Rat := ((1039934956249814112746889148649466468128729 : Rat) / 508350953284023132828197762702056506250000)
def q11EdgeS004G018082P05AtanArgument : Rat := ((866920374514319538277 : Rat) / 537013985387500000000)
theorem q11EdgeS004G018082P05U_exact : q11EdgeS004G018082X - pinnedEdge 5 = q11EdgeS004G018082P05U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (28 : Int) * 1425974688813266605000) * (712987344406633302500 : Int) = (866920374514319538277 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 5) = N3.frac (866920374514319538277) (712987344406633302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P05U = N3.frac (866920374514319538277) (712987344406633302500) := rfl
  have hInt9 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (866920374514319538277 : Int) * 712987344406633302500 = (866920374514319538277 : Int) * 712987344406633302500 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 5) = q11EdgeS004G018082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P05LogArgument_exact : q11EdgeS004G018082P05U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P05LogArgument := by
  have hBridge1 : q11EdgeS004G018082P05U = N3.frac (866920374514319538277) (712987344406633302500) := rfl
  have hInt2 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (866920374514319538277 : Int) * (866920374514319538277 : Int) * (508350953284023132828197762702056506250000 : Int) = (751550935748048049221732898649466468128729 : Int) * 712987344406633302500 * 712987344406633302500 := rfl
  have hBridge6 : (q11EdgeS004G018082P05U * q11EdgeS004G018082P05U) = N3.frac (751550935748048049221732898649466468128729) (508350953284023132828197762702056506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05U ^ 2) = (q11EdgeS004G018082P05U * q11EdgeS004G018082P05U) := pow_two q11EdgeS004G018082P05U
  have hBridge8 : (q11EdgeS004G018082P05U ^ 2) = N3.frac (751550935748048049221732898649466468128729) (508350953284023132828197762702056506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((751550935748048049221732898649466468128729 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 508350953284023132828197762702056506250000) * (508350953284023132828197762702056506250000 : Int) = (1039934956249814112746889148649466468128729 : Int) * 508350953284023132828197762702056506250000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P05U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (1039934956249814112746889148649466468128729) (508350953284023132828197762702056506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P05LogArgument = N3.frac (1039934956249814112746889148649466468128729) (508350953284023132828197762702056506250000) := rfl
  have hInt23 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1039934956249814112746889148649466468128729 : Int) * 508350953284023132828197762702056506250000 = (1039934956249814112746889148649466468128729 : Int) * 508350953284023132828197762702056506250000 := rfl
  have hBridge26 : ((q11EdgeS004G018082P05U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P05AtanArgument_exact : q11EdgeS004G018082P05U / q11EdgeS004G018082Y = q11EdgeS004G018082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P05U = N3.frac (866920374514319538277) (712987344406633302500) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (866920374514319538277 : Int) * 285194937762653321 * (537013985387500000000 : Int) = (866920374514319538277 : Int) * 712987344406633302500 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P05U / q11EdgeS004G018082Y) = N3.frac (866920374514319538277) (537013985387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P05AtanArgument = N3.frac (866920374514319538277) (537013985387500000000) := rfl
  have hInt10 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (866920374514319538277 : Int) * 537013985387500000000 = (866920374514319538277 : Int) * 537013985387500000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P05U / q11EdgeS004G018082Y) = q11EdgeS004G018082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P05LogK : Int := 1
def q11EdgeS004G018082P05LogDown : Rat := ((1124636994521 : Rat) / 1099511627776)
def q11EdgeS004G018082P05LogUp : Rat := ((562318497261 : Rat) / 549755813888)
def q11EdgeS004G018082P05LogY : Rat := ((25125366745 : Rat) / 2224148622297)
theorem q11EdgeS004G018082P05LogK_exact : logRed q11EdgeS004G018082P05LogArgument = q11EdgeS004G018082P05LogK := by
  have hBridge1 : q11EdgeS004G018082P05LogArgument = N3.frac (1039934956249814112746889148649466468128729) (508350953284023132828197762702056506250000) := rfl
  have hInt2 : (508350953284023132828197762702056506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (157620209034543335413115543505832718131369 : Int) * 1039934956249814112746889148649466468128729 + (-322444099155338448750404795061175056886564 : Int) * 508350953284023132828197762702056506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P05LogArgument.num = (1039934956249814112746889148649466468128729 : Int) ∧ q11EdgeS004G018082P05LogArgument.den = (508350953284023132828197762702056506250000 : Nat) := N3.canonical hInt2 (157620209034543335413115543505832718131369) (-322444099155338448750404795061175056886564) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1039934956249814112746889148649466468128729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1039934956249814112746889148649466468128729 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1039934956249814112746889148649466468128729 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 508350953284023132828197762702056506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (508350953284023132828197762702056506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 508350953284023132828197762702056506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1016701906568046265656395525404113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1039934956249814112746889148649466468128729 : Int) * 1 * (1016701906568046265656395525404113012500000 : Int) = (1039934956249814112746889148649466468128729 : Int) * 508350953284023132828197762702056506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P05LogArgument / pow2z (1 : Int)) = N3.frac (1039934956249814112746889148649466468128729) (1016701906568046265656395525404113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1016701906568046265656395525404113012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016701906568046265656395525404113012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1039934956249814112746889148649466468128729 : Int) * 3 ≤ (4 : Int) * 1016701906568046265656395525404113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947002757522742724384914655668052645613813 rfl
  have hBridge42 : (q11EdgeS004G018082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1016701906568046265656395525404113012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016701906568046265656395525404113012499999 rfl
  have hInt45 : (2 : Int) * 1016701906568046265656395525404113012500000 ≤ (1039934956249814112746889148649466468128729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1086401055613349806927876395140173379386187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1039934956249814112746889148649466468128729 : Int) - (Nat.log2 508350953284023132828197762702056506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G018082P05LogDown_exact : rdn (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK) = q11EdgeS004G018082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogArgument = N3.frac (1039934956249814112746889148649466468128729) (508350953284023132828197762702056506250000) := rfl
  have hInt10 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016701906568046265656395525404113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1039934956249814112746889148649466468128729 : Int) * 1 * (1016701906568046265656395525404113012500000 : Int) = (1039934956249814112746889148649466468128729 : Int) * 508350953284023132828197762702056506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK) = N3.frac (1039934956249814112746889148649466468128729) (1016701906568046265656395525404113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1016701906568046265656395525404113012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1124636994521 : Int) * 1016701906568046265656395525404113012500000 ≤ (1039934956249814112746889148649466468128729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 938357621063073539291346056321142987476704 rfl
  have hInt18 : (1039934956249814112746889148649466468128729 : Int) * 1099511627776 < ((1124636994521 : Int)+1) * 1016701906568046265656395525404113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78344285504972726365049469082970025023295 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK)) = N3.frac (1124636994521) 1099511627776 := root129_rdn_cert (1124636994521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P05LogDown = N3.frac (1124636994521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124636994521 : Int) * 1099511627776 = (1124636994521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK)) = q11EdgeS004G018082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P05LogUp_exact : rup (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK) = q11EdgeS004G018082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogArgument = N3.frac (1039934956249814112746889148649466468128729) (508350953284023132828197762702056506250000) := rfl
  have hInt10 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016701906568046265656395525404113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1039934956249814112746889148649466468128729 : Int) * 1 * (1016701906568046265656395525404113012500000 : Int) = (1039934956249814112746889148649466468128729 : Int) * 508350953284023132828197762702056506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK) = N3.frac (1039934956249814112746889148649466468128729) (1016701906568046265656395525404113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1016701906568046265656395525404113012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1124636994522 : Int)-1) * 1016701906568046265656395525404113012500000 < (1039934956249814112746889148649466468128729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938357621063073539291346056321142987476703 rfl
  have hInt18 : (1039934956249814112746889148649466468128729 : Int) * 1099511627776 ≤ (1124636994522 : Int) * 1016701906568046265656395525404113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78344285504972726365049469082970025023296 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK)) = N3.frac (1124636994522) 1099511627776 := root129_rup_cert (1124636994522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P05LogUp = N3.frac (562318497261) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124636994522 : Int) * 549755813888 = (562318497261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P05LogArgument / pow2z q11EdgeS004G018082P05LogK)) = q11EdgeS004G018082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P05LogY_exact : logCoordinate q11EdgeS004G018082P05LogDown = q11EdgeS004G018082P05LogY := by
  have hBridge1 : q11EdgeS004G018082P05LogDown = N3.frac (1124636994521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1124636994521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (25125366745 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P05LogDown - (1 : Rat)) = N3.frac (25125366745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1124636994521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2224148622297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P05LogDown + (1 : Rat)) = N3.frac (2224148622297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25125366745 : Int) * 1099511627776 * (2224148622297 : Int) = (25125366745 : Int) * 1099511627776 * (2224148622297 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P05LogDown - (1 : Rat)) / (q11EdgeS004G018082P05LogDown + (1 : Rat))) = N3.frac (25125366745) (2224148622297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P05LogDown = ((q11EdgeS004G018082P05LogDown - (1 : Rat)) / (q11EdgeS004G018082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P05LogDown = N3.frac (25125366745) (2224148622297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt23 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25125366745 : Int) * 2224148622297 = (25125366745 : Int) * 2224148622297 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P05LogDown = q11EdgeS004G018082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P05LogH0 : Rat := ((10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988 : Rat) / 10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513)
def q11EdgeS004G018082P05LogH1 : Rat := ((731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059 : Rat) / 2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457)
def q11EdgeS004G018082P05LogH2 : Rat := ((443908893259441072312649344015435329345646760567339707496980283214492033248 : Rat) / 2219342147355699443486959024858107508228199099098801452673998028717660684365)
def q11EdgeS004G018082P05LogH3 : Rat := ((12819518579713274079761403414880502763232868957371 : Rat) / 89727723195820662071850077129264283499985240989497)
def q11EdgeS004G018082P05LogH4 : Rat := ((2015588503378100429191612 : Rat) / 18138402678240691607039433)
def q11EdgeS004G018082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P05LogP1 : Rat := ((631284054070751895025 : Rat) / 4946837094065643165556209)
def q11EdgeS004G018082P05LogP2 : Rat := ((398519556924004002244134693349628619750625 : Rat) / 24471197235223816928686384671617531863632338451681)
def q11EdgeS004G018082P05LogP3 : Rat := ((251579041521465030305799090009257276716432508761081861678140625 : Rat) / 121055026219401787826561401355896773176083587223570988327672619748236037329)
def q11EdgeS004G018082P05LogP4 : Rat := ((158817837250904466286894519358959172039624819668544684618405313614977125837187890625 : Rat) / 598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761)
def q11EdgeS004G018082P05LogP5 : Rat := ((100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625 : Rat) / 2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049)
def q11EdgeS004G018082P05LogP6 : Rat := ((63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625 : Rat) / 14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241)
theorem q11EdgeS004G018082P05LogH6_exact : hsum (q11EdgeS004G018082P05LogY ^ 2) 6 0 = q11EdgeS004G018082P05LogH6 := by
  have hBridge1 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt2 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge6 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge8 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P05LogH5_exact : hsum (q11EdgeS004G018082P05LogY ^ 2) 5 1 = q11EdgeS004G018082P05LogH5 := by
  have hBridge1 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt2 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge6 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge8 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631284054070751895025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4946837094065643165556209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH6)) = q11EdgeS004G018082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 5 0 q11EdgeS004G018082P05LogH6 q11EdgeS004G018082P05LogH5 q11EdgeS004G018082P05LogH6_exact hBridge32
theorem q11EdgeS004G018082P05LogH4_exact : hsum (q11EdgeS004G018082P05LogY ^ 2) 4 2 = q11EdgeS004G018082P05LogH4 := by
  have hBridge1 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt2 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge6 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge8 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogH4 = N3.frac (2015588503378100429191612) (18138402678240691607039433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54415208034722074821118299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631284054070751895025 : Int) * (1 : Int) * (54415208034722074821118299 : Int) = (631284054070751895025 : Int) * 4946837094065643165556209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH5) = N3.frac (631284054070751895025) (54415208034722074821118299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54415208034722074821118299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18138402678240691607039433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54415208034722074821118299 + (631284054070751895025 : Int) * 9) * (18138402678240691607039433 : Int) = (2015588503378100429191612 : Int) * 9 * 54415208034722074821118299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH5)) = N3.frac (2015588503378100429191612) (18138402678240691607039433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18138402678240691607039433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18138402678240691607039433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2015588503378100429191612 : Int) * 18138402678240691607039433 = (2015588503378100429191612 : Int) * 18138402678240691607039433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH5)) = q11EdgeS004G018082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 4 1 q11EdgeS004G018082P05LogH5 q11EdgeS004G018082P05LogH4 q11EdgeS004G018082P05LogH5_exact hBridge32
theorem q11EdgeS004G018082P05LogH3_exact : hsum (q11EdgeS004G018082P05LogY ^ 2) 3 3 = q11EdgeS004G018082P05LogH3 := by
  have hBridge1 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt2 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge6 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge8 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogH3 = N3.frac (12819518579713274079761403414880502763232868957371) (89727723195820662071850077129264283499985240989497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P05LogH4 = N3.frac (2015588503378100429191612) (18138402678240691607039433) := rfl
  have hInt19 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18138402678240691607039433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89727723195820662071850077129264283499985240989497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631284054070751895025 : Int) * (2015588503378100429191612 : Int) * (89727723195820662071850077129264283499985240989497 : Int) = (1272408881750926639963824985605120377834530300 : Int) * 4946837094065643165556209 * 18138402678240691607039433 := rfl
  have hBridge23 : ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH4) = N3.frac (1272408881750926639963824985605120377834530300) (89727723195820662071850077129264283499985240989497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89727723195820662071850077129264283499985240989497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89727723195820662071850077129264283499985240989497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89727723195820662071850077129264283499985240989497 + (1272408881750926639963824985605120377834530300 : Int) * 7) * (89727723195820662071850077129264283499985240989497 : Int) = (12819518579713274079761403414880502763232868957371 : Int) * 7 * 89727723195820662071850077129264283499985240989497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH4)) = N3.frac (12819518579713274079761403414880502763232868957371) (89727723195820662071850077129264283499985240989497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89727723195820662071850077129264283499985240989497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89727723195820662071850077129264283499985240989497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12819518579713274079761403414880502763232868957371 : Int) * 89727723195820662071850077129264283499985240989497 = (12819518579713274079761403414880502763232868957371 : Int) * 89727723195820662071850077129264283499985240989497 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH4)) = q11EdgeS004G018082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 3 2 q11EdgeS004G018082P05LogH4 q11EdgeS004G018082P05LogH3 q11EdgeS004G018082P05LogH4_exact hBridge32
theorem q11EdgeS004G018082P05LogH2_exact : hsum (q11EdgeS004G018082P05LogY ^ 2) 2 4 = q11EdgeS004G018082P05LogH2 := by
  have hBridge1 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt2 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge6 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge8 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogH2 = N3.frac (443908893259441072312649344015435329345646760567339707496980283214492033248) (2219342147355699443486959024858107508228199099098801452673998028717660684365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P05LogH3 = N3.frac (12819518579713274079761403414880502763232868957371) (89727723195820662071850077129264283499985240989497) := rfl
  have hInt19 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89727723195820662071850077129264283499985240989497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443868429471139888697391804971621501645639819819760290534799605743532136873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631284054070751895025 : Int) * (12819518579713274079761403414880502763232868957371 : Int) * (443868429471139888697391804971621501645639819819760290534799605743532136873 : Int) = (8092757660236723051507808762765540001388149515883392436135494191979275 : Int) * 4946837094065643165556209 * 89727723195820662071850077129264283499985240989497 := rfl
  have hBridge23 : ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH3) = N3.frac (8092757660236723051507808762765540001388149515883392436135494191979275) (443868429471139888697391804971621501645639819819760290534799605743532136873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443868429471139888697391804971621501645639819819760290534799605743532136873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2219342147355699443486959024858107508228199099098801452673998028717660684365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443868429471139888697391804971621501645639819819760290534799605743532136873 + (8092757660236723051507808762765540001388149515883392436135494191979275 : Int) * 5) * (2219342147355699443486959024858107508228199099098801452673998028717660684365 : Int) = (443908893259441072312649344015435329345646760567339707496980283214492033248 : Int) * 5 * 443868429471139888697391804971621501645639819819760290534799605743532136873 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH3)) = N3.frac (443908893259441072312649344015435329345646760567339707496980283214492033248) (2219342147355699443486959024858107508228199099098801452673998028717660684365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2219342147355699443486959024858107508228199099098801452673998028717660684365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2219342147355699443486959024858107508228199099098801452673998028717660684365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (443908893259441072312649344015435329345646760567339707496980283214492033248 : Int) * 2219342147355699443486959024858107508228199099098801452673998028717660684365 = (443908893259441072312649344015435329345646760567339707496980283214492033248 : Int) * 2219342147355699443486959024858107508228199099098801452673998028717660684365 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH3)) = q11EdgeS004G018082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 2 3 q11EdgeS004G018082P05LogH3 q11EdgeS004G018082P05LogH2 q11EdgeS004G018082P05LogH3_exact hBridge32
theorem q11EdgeS004G018082P05LogH1_exact : hsum (q11EdgeS004G018082P05LogY ^ 2) 1 5 = q11EdgeS004G018082P05LogH1 := by
  have hBridge1 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt2 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge6 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge8 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogH1 = N3.frac (731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059) (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P05LogH2 = N3.frac (443908893259441072312649344015435329345646760567339707496980283214492033248) (2219342147355699443486959024858107508228199099098801452673998028717660684365) := rfl
  have hInt19 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2219342147355699443486959024858107508228199099098801452673998028717660684365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631284054070751895025 : Int) * (443908893259441072312649344015435329345646760567339707496980283214492033248 : Int) * (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) = (56046521154976125864038467641788530730312049332891410417651926874810647360397347457412261158240 : Int) * 4946837094065643165556209 * 2219342147355699443486959024858107508228199099098801452673998028717660684365 := rfl
  have hBridge23 : ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH2) = N3.frac (56046521154976125864038467641788530730312049332891410417651926874810647360397347457412261158240) (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 + (56046521154976125864038467641788530730312049332891410417651926874810647360397347457412261158240 : Int) * 3) * (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) = (731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059 : Int) * 3 * 2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH2)) = N3.frac (731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059) (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059 : Int) * 2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 = (731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059 : Int) * 2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH2)) = q11EdgeS004G018082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 1 4 q11EdgeS004G018082P05LogH2 q11EdgeS004G018082P05LogH1 q11EdgeS004G018082P05LogH2_exact hBridge32
theorem q11EdgeS004G018082P05LogH0_exact : hsum (q11EdgeS004G018082P05LogY ^ 2) 0 6 = q11EdgeS004G018082P05LogH0 := by
  have hBridge1 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt2 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge6 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge8 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P05LogH0 = N3.frac (10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988) (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P05LogH1 = N3.frac (731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059) (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457) := rfl
  have hInt19 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (631284054070751895025 : Int) * (731970983785319820349943250342571332978903869732466134556278405627819165802116913586311142048823059 : Int) * (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) = (462081610106153296083188798811646363480051233600496843971274641843879432876112357829248622450786568813427378495167381475 : Int) * 4946837094065643165556209 * 2195744811792494532672237635624788633344520673049399729437582261102833065464269548716561189362994457 := rfl
  have hBridge23 : ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH1) = N3.frac (462081610106153296083188798811646363480051233600496843971274641843879432876112357829248622450786568813427378495167381475) (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 + (462081610106153296083188798811646363480051233600496843971274641843879432876112357829248622450786568813427378495167381475 : Int) * 1) * (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) = (10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988 : Int) * 1 * 10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH1)) = N3.frac (10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988) (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988 : Int) * 10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 = (10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988 : Int) * 10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P05LogY ^ 2) * q11EdgeS004G018082P05LogH1)) = q11EdgeS004G018082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 0 5 q11EdgeS004G018082P05LogH1 q11EdgeS004G018082P05LogH0 q11EdgeS004G018082P05LogH1_exact hBridge32
theorem q11EdgeS004G018082P05LogP0_exact : (q11EdgeS004G018082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P05LogP0 := by
  have hBridge1 : q11EdgeS004G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P05LogP1_exact : (q11EdgeS004G018082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P05LogP1 := by
  have hBridge1 : q11EdgeS004G018082P05LogP1 = N3.frac (631284054070751895025) (4946837094065643165556209) := rfl
  have hBridge2 : q11EdgeS004G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt4 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge8 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge10 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (631284054070751895025 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 1 * 4946837094065643165556209 := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogP0 * (q11EdgeS004G018082P05LogY ^ 2)) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631284054070751895025 : Int) * 4946837094065643165556209 = (631284054070751895025 : Int) * 4946837094065643165556209 := rfl
  have hBridge19 : (q11EdgeS004G018082P05LogP0 * (q11EdgeS004G018082P05LogY ^ 2)) = q11EdgeS004G018082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 0 q11EdgeS004G018082P05LogP0 q11EdgeS004G018082P05LogP1 q11EdgeS004G018082P05LogP0_exact hBridge19
theorem q11EdgeS004G018082P05LogP2_exact : (q11EdgeS004G018082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P05LogP2 := by
  have hBridge1 : q11EdgeS004G018082P05LogP2 = N3.frac (398519556924004002244134693349628619750625) (24471197235223816928686384671617531863632338451681) := rfl
  have hBridge2 : q11EdgeS004G018082P05LogP1 = N3.frac (631284054070751895025) (4946837094065643165556209) := rfl
  have hBridge3 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt4 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge8 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge10 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge9.trans hBridge8
  have hInt11 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24471197235223816928686384671617531863632338451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (631284054070751895025 : Int) * (631284054070751895025 : Int) * (24471197235223816928686384671617531863632338451681 : Int) = (398519556924004002244134693349628619750625 : Int) * 4946837094065643165556209 * 4946837094065643165556209 := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogP1 * (q11EdgeS004G018082P05LogY ^ 2)) = N3.frac (398519556924004002244134693349628619750625) (24471197235223816928686384671617531863632338451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24471197235223816928686384671617531863632338451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24471197235223816928686384671617531863632338451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398519556924004002244134693349628619750625 : Int) * 24471197235223816928686384671617531863632338451681 = (398519556924004002244134693349628619750625 : Int) * 24471197235223816928686384671617531863632338451681 := rfl
  have hBridge19 : (q11EdgeS004G018082P05LogP1 * (q11EdgeS004G018082P05LogY ^ 2)) = q11EdgeS004G018082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 1 q11EdgeS004G018082P05LogP1 q11EdgeS004G018082P05LogP2 q11EdgeS004G018082P05LogP1_exact hBridge19
theorem q11EdgeS004G018082P05LogP3_exact : (q11EdgeS004G018082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P05LogP3 := by
  have hBridge1 : q11EdgeS004G018082P05LogP3 = N3.frac (251579041521465030305799090009257276716432508761081861678140625) (121055026219401787826561401355896773176083587223570988327672619748236037329) := rfl
  have hBridge2 : q11EdgeS004G018082P05LogP2 = N3.frac (398519556924004002244134693349628619750625) (24471197235223816928686384671617531863632338451681) := rfl
  have hBridge3 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt4 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge8 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge10 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge9.trans hBridge8
  have hInt11 : (24471197235223816928686384671617531863632338451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121055026219401787826561401355896773176083587223570988327672619748236037329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398519556924004002244134693349628619750625 : Int) * (631284054070751895025 : Int) * (121055026219401787826561401355896773176083587223570988327672619748236037329 : Int) = (251579041521465030305799090009257276716432508761081861678140625 : Int) * 24471197235223816928686384671617531863632338451681 * 4946837094065643165556209 := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogP2 * (q11EdgeS004G018082P05LogY ^ 2)) = N3.frac (251579041521465030305799090009257276716432508761081861678140625) (121055026219401787826561401355896773176083587223570988327672619748236037329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121055026219401787826561401355896773176083587223570988327672619748236037329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121055026219401787826561401355896773176083587223570988327672619748236037329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251579041521465030305799090009257276716432508761081861678140625 : Int) * 121055026219401787826561401355896773176083587223570988327672619748236037329 = (251579041521465030305799090009257276716432508761081861678140625 : Int) * 121055026219401787826561401355896773176083587223570988327672619748236037329 := rfl
  have hBridge19 : (q11EdgeS004G018082P05LogP2 * (q11EdgeS004G018082P05LogY ^ 2)) = q11EdgeS004G018082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 2 q11EdgeS004G018082P05LogP2 q11EdgeS004G018082P05LogP3 q11EdgeS004G018082P05LogP2_exact hBridge19
theorem q11EdgeS004G018082P05LogP4_exact : (q11EdgeS004G018082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P05LogP4 := by
  have hBridge1 : q11EdgeS004G018082P05LogP4 = N3.frac (158817837250904466286894519358959172039624819668544684618405313614977125837187890625) (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761) := rfl
  have hBridge2 : q11EdgeS004G018082P05LogP3 = N3.frac (251579041521465030305799090009257276716432508761081861678140625) (121055026219401787826561401355896773176083587223570988327672619748236037329) := rfl
  have hBridge3 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt4 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge8 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge10 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge9.trans hBridge8
  have hInt11 : (121055026219401787826561401355896773176083587223570988327672619748236037329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (251579041521465030305799090009257276716432508761081861678140625 : Int) * (631284054070751895025 : Int) * (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 : Int) = (158817837250904466286894519358959172039624819668544684618405313614977125837187890625 : Int) * 121055026219401787826561401355896773176083587223570988327672619748236037329 * 4946837094065643165556209 := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogP3 * (q11EdgeS004G018082P05LogY ^ 2)) = N3.frac (158817837250904466286894519358959172039624819668544684618405313614977125837187890625) (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158817837250904466286894519358959172039624819668544684618405313614977125837187890625 : Int) * 598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 = (158817837250904466286894519358959172039624819668544684618405313614977125837187890625 : Int) * 598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 := rfl
  have hBridge19 : (q11EdgeS004G018082P05LogP3 * (q11EdgeS004G018082P05LogY ^ 2)) = q11EdgeS004G018082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 3 q11EdgeS004G018082P05LogP3 q11EdgeS004G018082P05LogP4 q11EdgeS004G018082P05LogP3_exact hBridge19
theorem q11EdgeS004G018082P05LogP5_exact : (q11EdgeS004G018082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P05LogP5 := by
  have hBridge1 : q11EdgeS004G018082P05LogP5 = N3.frac (100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625) (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049) := rfl
  have hBridge2 : q11EdgeS004G018082P05LogP4 = N3.frac (158817837250904466286894519358959172039624819668544684618405313614977125837187890625) (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761) := rfl
  have hBridge3 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt4 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge8 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge10 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge9.trans hBridge8
  have hInt11 : (598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158817837250904466286894519358959172039624819668544684618405313614977125837187890625 : Int) * (631284054070751895025 : Int) * (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 : Int) = (100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625 : Int) * 598839494125225781637882991534033263639414729013472653482976980300772654217528058740880324371725761 * 4946837094065643165556209 := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogP4 * (q11EdgeS004G018082P05LogY ^ 2)) = N3.frac (100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625) (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625 : Int) * 2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 = (100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625 : Int) * 2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 := rfl
  have hBridge19 : (q11EdgeS004G018082P05LogP4 * (q11EdgeS004G018082P05LogY ^ 2)) = q11EdgeS004G018082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 4 q11EdgeS004G018082P05LogP4 q11EdgeS004G018082P05LogP5 q11EdgeS004G018082P05LogP4_exact hBridge19
theorem q11EdgeS004G018082P05LogP6_exact : (q11EdgeS004G018082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P05LogP6 := by
  have hBridge1 : q11EdgeS004G018082P05LogP6 = N3.frac (63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625) (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241) := rfl
  have hBridge2 : q11EdgeS004G018082P05LogP5 = N3.frac (100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625) (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049) := rfl
  have hBridge3 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hInt4 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge8 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge10 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge9.trans hBridge8
  have hInt11 : (2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100259168158499849593570626636339239912590714432786275167631778214647300047557180428467526628701181640625 : Int) * (631284054070751895025 : Int) * (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 : Int) = (63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625 : Int) * 2962361422930171697785882300986450942244325631412528257099875723325394936474301858169599320298539602712371553802546778800049 * 4946837094065643165556209 := rfl
  have hBridge15 : (q11EdgeS004G018082P05LogP5 * (q11EdgeS004G018082P05LogY ^ 2)) = N3.frac (63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625) (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625 : Int) * 14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 = (63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625 : Int) * 14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 := rfl
  have hBridge19 : (q11EdgeS004G018082P05LogP5 * (q11EdgeS004G018082P05LogY ^ 2)) = q11EdgeS004G018082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05LogY ^ 2) 5 q11EdgeS004G018082P05LogP5 q11EdgeS004G018082P05LogP6 q11EdgeS004G018082P05LogP5_exact hBridge19
def q11EdgeS004G018082P05LogPositive : QI := ⟨((393482988271 : Rat) / 549755813888), ((786965976543 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P05LogPositive_exact : logPos q11EdgeS004G018082P05LogArgument q11EdgeS004G018082P05LogK = q11EdgeS004G018082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P05LogArgument q11EdgeS004G018082P05LogK q11EdgeS004G018082P05LogDown q11EdgeS004G018082P05LogUp q11EdgeS004G018082P05LogY q11EdgeS004G018082P05LogH0 q11EdgeS004G018082P05LogP6 q11EdgeS004G018082P05LogPositive
    q11EdgeS004G018082P05LogDown_exact q11EdgeS004G018082P05LogUp_exact q11EdgeS004G018082P05LogY_exact q11EdgeS004G018082P05LogH0_exact q11EdgeS004G018082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P05LogDown = N3.frac (1124636994521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P05LogUp = N3.frac (562318497261) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082P05LogY = N3.frac (25125366745) (2224148622297) := rfl
  have hBridge7 : q11EdgeS004G018082P05LogH0 = N3.frac (10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988) (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513) := rfl
  have hBridge8 : q11EdgeS004G018082P05LogP6 = N3.frac (63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625) (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1124636994521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124636994520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2224148622297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224148622296 rfl
  have hInt15 : (0 : Int) * 2224148622297 ≤ (25125366745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25125366745 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G018082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25125366745 : Int) * (10862453965687402378510984959082465101259340699746204106210182260168291979838649592313026756383762663180842457987833356314988 : Int) * (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 : Int) = (272923139638575630786473804108125754367804496438028306590155761340021341413688216932409530095139806875456575015011567825358335240274060 : Int) * 2224148622297 * 10861991884077296225214901770283653454895860648512603609366210985526448100405773479955197507761311876612029030609338188933513 := rfl
  have hBridge21 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0) = N3.frac (272923139638575630786473804108125754367804496438028306590155761340021341413688216932409530095139806875456575015011567825358335240274060) (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (272923139638575630786473804108125754367804496438028306590155761340021341413688216932409530095139806875456575015011567825358335240274060 : Int) * (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 : Int) = (545846279277151261572947608216251508735608992876056613180311522680042682827376433864819060190279613750913150030023135650716670480548120 : Int) * 1 * 24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) = N3.frac (545846279277151261572947608216251508735608992876056613180311522680042682827376433864819060190279613750913150030023135650716670480548120) (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32593384244113824675773214546285739287909362322917072655625889565352482113288510656566638851519249582712079597191702800239727479025966587461273832961066597811577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25125366745 : Int) * (63292014132859025750663521438231216981996614602469538706720365489492477604273097348056880354879353666339379249280957275390625 : Int) * (32593384244113824675773214546285739287909362322917072655625889565352482113288510656566638851519249582712079597191702800239727479025966587461273832961066597811577 : Int) = (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625 : Int) * 2224148622297 * 14654319372980054307718892364960504988913502715201989028416149981506445196889858034446742568127071429122482167804668224370907627407556859804681454241 := rfl
  have hBridge31 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) = N3.frac (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625) (32593384244113824675773214546285739287909362322917072655625889565352482113288510656566638851519249582712079597191702800239727479025966587461273832961066597811577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2224148622297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (25125366745 : Int) * (25125366745 : Int) * (4946837094065643165556209 : Int) = (631284054070751895025 : Int) * 2224148622297 * 2224148622297 := rfl
  have hBridge36 : (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) = N3.frac (631284054070751895025) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G018082P05LogY ^ 2) = (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogY) := pow_two q11EdgeS004G018082P05LogY
  have hBridge38 : (q11EdgeS004G018082P05LogY ^ 2) = N3.frac (631284054070751895025) (4946837094065643165556209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4946837094065643165556209 - (631284054070751895025 : Int) * 1) * (4946837094065643165556209 : Int) = (4946205810011572413661184 : Int) * 1 * 4946837094065643165556209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2)) = N3.frac (4946205810011572413661184) (4946837094065643165556209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32593384244113824675773214546285739287909362322917072655625889565352482113288510656566638851519249582712079597191702800239727479025966587461273832961066597811577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4946837094065643165556209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32589224882616719165687469692679065956644037589909712561012370908208268989852420260349905080428986520431321090318566732769822409683418307873744326043541807562752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4946205810011572413661184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625 : Int) * 4946837094065643165556209 * (32589224882616719165687469692679065956644037589909712561012370908208268989852420260349905080428986520431321090318566732769822409683418307873744326043541807562752 : Int) = (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625 : Int) * 32593384244113824675773214546285739287909362322917072655625889565352482113288510656566638851519249582712079597191702800239727479025966587461273832961066597811577 * (4946205810011572413661184 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))) = N3.frac (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625) (32589224882616719165687469692679065956644037589909712561012370908208268989852420260349905080428986520431321090318566732769822409683418307873744326043541807562752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32589224882616719165687469692679065956644037589909712561012370908208268989852420260349905080428986520431321090318566732769822409683418307873744326043541807562752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625 : Int) * (16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 : Int) = (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625 : Int) * 1 * 32589224882616719165687469692679065956644037589909712561012370908208268989852420260349905080428986520431321090318566732769822409683418307873744326043541807562752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2)))) = N3.frac (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625) (16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G018082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G018082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G018082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((562318497261 : Int) * 1099511627776 - (1124636994521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G018082P05LogUp - q11EdgeS004G018082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1124636994521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1124636994521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1124636994521 : Int) = (1 : Int) * 1099511627776 * (1124636994521 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G018082P05LogUp - q11EdgeS004G018082P05LogDown) / q11EdgeS004G018082P05LogDown) = N3.frac (1) (1124636994521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((545846279277151261572947608216251508735608992876056613180311522680042682827376433864819060190279613750913150030023135650716670480548120 : Int) * 16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 - (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625 : Int) * 24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361) * (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) = (4049802056900767393770217348561467866148284045401487647916851584855213879315350267707384885331000508497839145702484579116710566054329793566049716029457574839245 : Int) * 24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 * 16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) = N3.frac (4049802056900767393770217348561467866148284045401487647916851584855213879315350267707384885331000508497839145702484579116710566054329793566049716029457574839245) (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G018082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4049802056900767393770217348561467866148284045401487647916851584855213879315350267707384885331000508497839145702484579116710566054329793566049716029457574839245 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136) * (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 : Int) = (61173445438866439704823026266200403319943771018302342954202875361204307556195455737596719728094744312587205713793570613309951120209349917783565063395615099961697358509604223281 : Int) * 179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) + ((q11EdgeS004G018082P05LogK : Rat) * L2.lo)) = N3.frac (61173445438866439704823026266200403319943771018302342954202875361204307556195455737596719728094744312587205713793570613309951120209349917783565063395615099961697358509604223281) (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((545846279277151261572947608216251508735608992876056613180311522680042682827376433864819060190279613750913150030023135650716670480548120 : Int) * 16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 + (1590235067117806177368819903228729190780337004235469542697322179083939943726060550007016032036929511095337265273826829088865416259765625 : Int) * 24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361) * (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) = (4049802056900767393770252333732944457884186159439358679959048752269307059645289608795324732009762481829939300055189391565954663474165817756289671068615289682995 : Int) * 24158684284371713730368482405130574206606412690997404280012327728801676149773373812107011882171849775083988024407527975339422030682339361 * 16294612441308359582843734846339532978322018794954856280506185454104134494926210130174952540214493260215660545159283366384911204841709153936872163021770903781376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) = N3.frac (4049802056900767393770252333732944457884186159439358679959048752269307059645289608795324732009762481829939300055189391565954663474165817756289671068615289682995) (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1124636994521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4049802056900767393770252333732944457884186159439358679959048752269307059645289608795324732009762481829939300055189391565954663474165817756289671068615289682995 : Int) * 1124636994521 + (1 : Int) * 179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136) * (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) = (4049802057060143919464868409579713293405497758277746939264080235154749682219938680923211843691681147895160164417394602524934732487088050774641117269347763829811 : Int) * 179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 * 1124636994521 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) + ((q11EdgeS004G018082P05LogUp - q11EdgeS004G018082P05LogDown) / q11EdgeS004G018082P05LogDown)) = N3.frac (4049802057060143919464868409579713293405497758277746939264080235154749682219938680923211843691681147895160164417394602524934732487088050774641117269347763829811) (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G018082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4049802057060143919464868409579713293405497758277746939264080235154749682219938680923211843691681147895160164417394602524934732487088050774641117269347763829811 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136) * (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 : Int) = (61173445438942436354505019654315636446902854001407999651527995742103755579986843511687950329312428558092178885341111969048875352897066580304367286836333269023296896260439393999 : Int) * 179240736854391955411281083309734862761542206744503419085568039995145479444188311431924477942359425862372265996752117030234023253258800693305593793239479941595136 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) + ((q11EdgeS004G018082P05LogUp - q11EdgeS004G018082P05LogDown) / q11EdgeS004G018082P05LogDown)) + ((q11EdgeS004G018082P05LogK : Rat) * L2.hi)) = N3.frac (61173445438942436354505019654315636446902854001407999651527995742103755579986843511687950329312428558092178885341111969048875352897066580304367286836333269023296896260439393999) (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (786965976542 : Int) * 85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 ≤ (61173445438866439704823026266200403319943771018302342954202875361204307556195455737596719728094744312587205713793570613309951120209349917783565063395615099961697358509604223281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618810418226065033800698975319515440073730669625312094542825072240981410376801045103417594151276450458632689540438137706522320431740895073227234849083250774384869216465453056 rfl
  have hInt114 : (61173445438866439704823026266200403319943771018302342954202875361204307556195455737596719728094744312587205713793570613309951120209349917783565063395615099961697358509604223281 : Int) * 1099511627776 < ((786965976542 : Int)+1) * 85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84849833177656329476125659872172160299949980889910391128479654936430530928351298507015111698126739574308416144665245108063943174324385839329235625849368717225615130783534546943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) + ((q11EdgeS004G018082P05LogK : Rat) * L2.lo))) = N3.frac (786965976542) 1099511627776 := root129_rdn_cert (786965976542 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((786965976543 : Int)-1) * 85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 < (61173445438942436354505019654315636446902854001407999651527995742103755579986843511687950329312428558092178885341111969048875352897066580304367286836333269023296896260439393999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84178010415597047956850007059819315142836233739004567192448060691016127951451118516942550086514739401905117708722900503309657409357045051737324738226753417444325328835496116223 rfl
  have hInt118 : (61173445438942436354505019654315636446902854001407999651527995742103755579986843511687950329312428558092178885341111969048875352897066580304367286836333269023296896260439393999 : Int) * 1099511627776 ≤ (786965976543 : Int) * 85468643595882394509926358847491675740023711559535703223022480008671512338728099552118529292278016024767048834205683245770465494756126734402462860698451968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1290633180285346553076351787672360597187477820531136030574419317655384387276981035175979205763276622861931125482782742460808085399081682665138122471698550555674671164503883776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) + ((q11EdgeS004G018082P05LogUp - q11EdgeS004G018082P05LogDown) / q11EdgeS004G018082P05LogDown)) + ((q11EdgeS004G018082P05LogK : Rat) * L2.hi))) = N3.frac (786965976543) 1099511627776 := root129_rup_cert (786965976543 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G018082P05LogPositive.lo = N3.frac (393482988271) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G018082P05LogPositive.hi = N3.frac (786965976543) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (786965976542 : Int) * 549755813888 = (393482988271 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) + ((q11EdgeS004G018082P05LogK : Rat) * L2.lo))) = q11EdgeS004G018082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (786965976543 : Int) * 1099511627776 = (786965976543 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P05LogY * q11EdgeS004G018082P05LogP6) / ((1 : Rat) - (q11EdgeS004G018082P05LogY ^ 2))))) + ((q11EdgeS004G018082P05LogUp - q11EdgeS004G018082P05LogDown) / q11EdgeS004G018082P05LogDown)) + ((q11EdgeS004G018082P05LogK : Rat) * L2.hi))) = q11EdgeS004G018082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G018082P05LogValue : QI := ⟨((393482988271 : Rat) / 549755813888), ((786965976543 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P05LogValue_exact : logI q11EdgeS004G018082P05LogArgument = q11EdgeS004G018082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P05LogArgument q11EdgeS004G018082P05LogK q11EdgeS004G018082P05LogPositive q11EdgeS004G018082P05LogValue q11EdgeS004G018082P05LogK_exact q11EdgeS004G018082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P05LogArgument = N3.frac (1039934956249814112746889148649466468128729) (508350953284023132828197762702056506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (508350953284023132828197762702056506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508350953284023132828197762702056506249999 rfl
  have hInt7 : (0 : Int) * 508350953284023132828197762702056506250000 < (1039934956249814112746889148649466468128729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039934956249814112746889148649466468128728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P05LogPositive.lo = N3.frac (393482988271) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G018082P05LogPositive.hi = N3.frac (786965976543) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082P05LogValue.lo = N3.frac (393482988271) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G018082P05LogValue.hi = N3.frac (786965976543) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (393482988271 : Int) * 549755813888 = (393482988271 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G018082P05LogPositive.lo = q11EdgeS004G018082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (786965976543 : Int) * 1099511627776 = (786965976543 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082P05LogPositive.hi = q11EdgeS004G018082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P05AtanMagnitude : Rat := ((866920374514319538277 : Rat) / 537013985387500000000)
def q11EdgeS004G018082P05AtanReduced : Rat := ((537013985387500000000 : Rat) / 866920374514319538277)
def q11EdgeS004G018082P05AtanRatio : Rat := ((207107596260680461723 : Rat) / 2270854734416139076554)
def q11EdgeS004G018082P05AtanDown : Rat := ((100278193421 : Rat) / 1099511627776)
def q11EdgeS004G018082P05AtanUp : Rat := ((50139096711 : Rat) / 549755813888)
def q11EdgeS004G018082P05AtanIndex : Nat := 2
theorem q11EdgeS004G018082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P05AtanArgument = q11EdgeS004G018082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P05AtanArgument = N3.frac (866920374514319538277) (537013985387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt5 : (0 : Int) * 537013985387500000000 ≤ (866920374514319538277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 866920374514319538277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P05AtanMagnitude = N3.frac (866920374514319538277) (537013985387500000000) := rfl
  have hInt8 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (866920374514319538277 : Int) * 537013985387500000000 = (866920374514319538277 : Int) * 537013985387500000000 := rfl
  have hBridge11 : q11EdgeS004G018082P05AtanArgument = q11EdgeS004G018082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P05AtanMagnitude = q11EdgeS004G018082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P05AtanMagnitude = N3.frac (866920374514319538277) (537013985387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt5 : (1 : Int) * 537013985387500000000 < (866920374514319538277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329906389126819538276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (537013985387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 537013985387500000000 * (866920374514319538277 : Int) = (537013985387500000000 : Int) * 1 * (866920374514319538277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P05AtanMagnitude) = N3.frac (537013985387500000000) (866920374514319538277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P05AtanReduced = N3.frac (537013985387500000000) (866920374514319538277) := rfl
  have hInt14 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (537013985387500000000 : Int) * 866920374514319538277 = (537013985387500000000 : Int) * 866920374514319538277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P05AtanMagnitude) = q11EdgeS004G018082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P05AtanIndex_exact : atIdx q11EdgeS004G018082P05AtanReduced = q11EdgeS004G018082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P05AtanReduced = N3.frac (537013985387500000000) (866920374514319538277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (866920374514319538277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866920374514319538276 rfl
  have hInt12 : (1 : Int) * 866920374514319538277 ≤ (537013985387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3429191508585680461723 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (866920374514319538277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866920374514319538276 rfl
  have hInt24 : (3 : Int) * 866920374514319538277 ≤ (537013985387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695350759557041385169 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (866920374514319538277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866920374514319538276 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (537013985387500000000 : Int) * 8 < (5 : Int) * 866920374514319538277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38489989471597691384 rfl
  have hBridge37 : q11EdgeS004G018082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G018082P05AtanIndex]
theorem q11EdgeS004G018082P05AtanRatio_exact : (q11EdgeS004G018082P05AtanReduced - (q11EdgeS004G018082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P05AtanReduced * ((q11EdgeS004G018082P05AtanIndex : Rat) / 4)) = q11EdgeS004G018082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P05AtanReduced = N3.frac (537013985387500000000) (866920374514319538277) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G018082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1733840749028639076554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((537013985387500000000 : Int) * 2 - (1 : Int) * 866920374514319538277) * (1733840749028639076554 : Int) = (207107596260680461723 : Int) * 866920374514319538277 * 2 := rfl
  have hBridge16 : (q11EdgeS004G018082P05AtanReduced - ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (207107596260680461723) (1733840749028639076554) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (537013985387500000000 : Int) * (1 : Int) * (866920374514319538277 : Int) = (268506992693750000000 : Int) * 866920374514319538277 * 2 := rfl
  have hBridge22 : (q11EdgeS004G018082P05AtanReduced * ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (866920374514319538277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 866920374514319538277 + (268506992693750000000 : Int) * 1) * (866920374514319538277 : Int) = (1135427367208069538277 : Int) * 1 * 866920374514319538277 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P05AtanReduced * ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1135427367208069538277) (866920374514319538277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1733840749028639076554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (866920374514319538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2270854734416139076554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1135427367208069538277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (207107596260680461723 : Int) * 866920374514319538277 * (2270854734416139076554 : Int) = (207107596260680461723 : Int) * 1733840749028639076554 * (1135427367208069538277 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P05AtanReduced - ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P05AtanReduced * ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (207107596260680461723) (2270854734416139076554) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P05AtanRatio = N3.frac (207107596260680461723) (2270854734416139076554) := rfl
  have hInt35 : (2270854734416139076554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2270854734416139076554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (207107596260680461723 : Int) * 2270854734416139076554 = (207107596260680461723 : Int) * 2270854734416139076554 := rfl
  have hBridge38 : ((q11EdgeS004G018082P05AtanReduced - ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P05AtanReduced * ((q11EdgeS004G018082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P05AtanDown_exact : rdn q11EdgeS004G018082P05AtanRatio = q11EdgeS004G018082P05AtanDown := by
  have hBridge1 : q11EdgeS004G018082P05AtanRatio = N3.frac (207107596260680461723) (2270854734416139076554) := rfl
  have hInt2 : 0 < (2270854734416139076554 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100278193421 : Int) * 2270854734416139076554 ≤ (207107596260680461723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580205471736653466814 rfl
  have hInt4 : (207107596260680461723 : Int) * 1099511627776 < ((100278193421 : Int)+1) * 2270854734416139076554 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1690649262679485609739 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P05AtanRatio) = N3.frac (100278193421) 1099511627776 := root129_rdn_cert (100278193421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100278193421 : Int) * 1099511627776 = (100278193421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P05AtanRatio) = q11EdgeS004G018082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P05AtanUp_exact : rup q11EdgeS004G018082P05AtanRatio = q11EdgeS004G018082P05AtanUp := by
  have hBridge1 : q11EdgeS004G018082P05AtanRatio = N3.frac (207107596260680461723) (2270854734416139076554) := rfl
  have hInt2 : 0 < (2270854734416139076554 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100278193422 : Int)-1) * 2270854734416139076554 < (207107596260680461723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580205471736653466813 rfl
  have hInt4 : (207107596260680461723 : Int) * 1099511627776 ≤ (100278193422 : Int) * 2270854734416139076554 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1690649262679485609740 rfl
  have hBridge5 : (rup q11EdgeS004G018082P05AtanRatio) = N3.frac (100278193422) 1099511627776 := root129_rup_cert (100278193422 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P05AtanUp = N3.frac (50139096711) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100278193422 : Int) * 549755813888 = (50139096711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P05AtanRatio) = q11EdgeS004G018082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P05AtanH0 : Rat := ((1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G018082P05AtanH1 : Rat := ((350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G018082P05AtanH2 : Rat := ((173885288400643575232065218579001237163929249583591892448698375878201643899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G018082P05AtanH3 : Rat := ((143758973154082853957742281821047973972025765867695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082P05AtanH4 : Rat := ((13207682571078905532618767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P05AtanP1 : Rat := ((10055716075779487683241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082P05AtanP2 : Rat := ((101117425796690019278869664646474421552264081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082P05AtanP3 : Rat := ((1016808124125215296624145226429325773279903322111142002496909966521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082P05AtanP4 : Rat := ((10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082P05AtanP5 : Rat := ((102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082P05AtanP6 : Rat := ((1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082P05AtanH6_exact : hsum (-q11EdgeS004G018082P05AtanDown ^ 2) 6 0 = q11EdgeS004G018082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge8 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (-10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P05AtanH5_exact : hsum (-q11EdgeS004G018082P05AtanDown ^ 2) 5 1 = q11EdgeS004G018082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge8 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (-10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10055716075779487683241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH6)) = q11EdgeS004G018082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P05AtanDown ^ 2) 5 0 q11EdgeS004G018082P05AtanH6 q11EdgeS004G018082P05AtanH5 q11EdgeS004G018082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce275efd3f378c46 : q11EdgeS004G018082P05AtanH4 = N3.frac (13207682571078905532618767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanH4_exact : hsum (-q11EdgeS004G018082P05AtanDown ^ 2) 4 2 = q11EdgeS004G018082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge8 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (-10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P05AtanH4 = N3.frac (13207682571078905532618767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce275efd3f378c46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10055716075779487683241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10055716075779487683241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH5) = N3.frac (-10055716075779487683241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10055716075779487683241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13207682571078905532618767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH5)) = N3.frac (13207682571078905532618767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13207682571078905532618767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13207682571078905532618767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH5)) = q11EdgeS004G018082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P05AtanDown ^ 2) 4 1 q11EdgeS004G018082P05AtanH5 q11EdgeS004G018082P05AtanH4 q11EdgeS004G018082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8df83b81c35c059a : q11EdgeS004G018082P05AtanH3 = N3.frac (143758973154082853957742281821047973972025765867695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanH3_exact : hsum (-q11EdgeS004G018082P05AtanDown ^ 2) 3 3 = q11EdgeS004G018082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge8 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (-10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P05AtanH3 = N3.frac (143758973154082853957742281821047973972025765867695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8df83b81c35c059a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P05AtanH4 = N3.frac (13207682571078905532618767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce275efd3f378c46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10055716075779487683241 : Int) * (13207682571078905532618767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-132812705953790706346073802552006424844507983847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH4) = N3.frac (-132812705953790706346073802552006424844507983847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-132812705953790706346073802552006424844507983847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143758973154082853957742281821047973972025765867695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH4)) = N3.frac (143758973154082853957742281821047973972025765867695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143758973154082853957742281821047973972025765867695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143758973154082853957742281821047973972025765867695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH4)) = q11EdgeS004G018082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P05AtanDown ^ 2) 3 2 q11EdgeS004G018082P05AtanH4 q11EdgeS004G018082P05AtanH3 q11EdgeS004G018082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_15e2ce3249f931e5 : q11EdgeS004G018082P05AtanH2 = N3.frac (173885288400643575232065218579001237163929249583591892448698375878201643899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanH2_exact : hsum (-q11EdgeS004G018082P05AtanDown ^ 2) 2 4 = q11EdgeS004G018082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge8 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (-10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P05AtanH2 = N3.frac (173885288400643575232065218579001237163929249583591892448698375878201643899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15e2ce3249f931e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P05AtanH3 = N3.frac (143758973154082853957742281821047973972025765867695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8df83b81c35c059a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10055716075779487683241 : Int) * (143758973154082853957742281821047973972025765867695 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-206514202483294679336246798909539180598331241418876881068127609953542785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH3) = N3.frac (-206514202483294679336246798909539180598331241418876881068127609953542785) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-206514202483294679336246798909539180598331241418876881068127609953542785 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173885288400643575232065218579001237163929249583591892448698375878201643899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH3)) = N3.frac (173885288400643575232065218579001237163929249583591892448698375878201643899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173885288400643575232065218579001237163929249583591892448698375878201643899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173885288400643575232065218579001237163929249583591892448698375878201643899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH3)) = q11EdgeS004G018082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P05AtanDown ^ 2) 2 3 q11EdgeS004G018082P05AtanH3 q11EdgeS004G018082P05AtanH2 q11EdgeS004G018082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f09cce7c2146a847 : q11EdgeS004G018082P05AtanH1 = N3.frac (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanH1_exact : hsum (-q11EdgeS004G018082P05AtanDown ^ 2) 1 5 = q11EdgeS004G018082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge8 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (-10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P05AtanH1 = N3.frac (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f09cce7c2146a847
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P05AtanH2 = N3.frac (173885288400643575232065218579001237163929249583591892448698375878201643899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15e2ce3249f931e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10055716075779487683241 : Int) * (173885288400643575232065218579001237163929249583591892448698375878201643899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1748541089911904080411660864584285204160172709688996049226397079356891252105898774621269192196659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH2) = N3.frac (-1748541089911904080411660864584285204160172709688996049226397079356891252105898774621269192196659) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1748541089911904080411660864584285204160172709688996049226397079356891252105898774621269192196659 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH2)) = N3.frac (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH2)) = q11EdgeS004G018082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P05AtanDown ^ 2) 1 4 q11EdgeS004G018082P05AtanH2 q11EdgeS004G018082P05AtanH1 q11EdgeS004G018082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_25b08f18d903e55a : q11EdgeS004G018082P05AtanH0 = N3.frac (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanH0_exact : hsum (-q11EdgeS004G018082P05AtanDown ^ 2) 0 6 = q11EdgeS004G018082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge8 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (-10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P05AtanH0 = N3.frac (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25b08f18d903e55a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P05AtanH1 = N3.frac (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f09cce7c2146a847
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10055716075779487683241 : Int) * (350689319837038259514766920653391813705286073479158710992035468211309363501699791979167475152338381 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3526432231089480012049798440464806156157866540391775940970301370791540671280995126020140739021865021003610253149374772821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH1) = N3.frac (-3526432231089480012049798440464806156157866540391775940970301370791540671280995126020140739021865021003610253149374772821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3526432231089480012049798440464806156157866540391775940970301370791540671280995126020140739021865021003610253149374772821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH1)) = N3.frac (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P05AtanDown ^ 2)) * q11EdgeS004G018082P05AtanH1)) = q11EdgeS004G018082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P05AtanDown ^ 2) 0 5 q11EdgeS004G018082P05AtanH1 q11EdgeS004G018082P05AtanH0 q11EdgeS004G018082P05AtanH1_exact hBridge33
theorem q11EdgeS004G018082P05AtanP0_exact : (q11EdgeS004G018082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16ca1e009ecd56a2 : q11EdgeS004G018082P05AtanP1 = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanP1_exact : (q11EdgeS004G018082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P05AtanP1 = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16ca1e009ecd56a2
  have hBridge2 : q11EdgeS004G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge10 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10055716075779487683241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05AtanP0 * (q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10055716075779487683241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10055716075779487683241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P05AtanP0 * (q11EdgeS004G018082P05AtanDown ^ 2)) = q11EdgeS004G018082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05AtanDown ^ 2) 0 q11EdgeS004G018082P05AtanP0 q11EdgeS004G018082P05AtanP1 q11EdgeS004G018082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aa1e892927f3de9a : q11EdgeS004G018082P05AtanP2 = N3.frac (101117425796690019278869664646474421552264081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanP2_exact : (q11EdgeS004G018082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P05AtanP2 = N3.frac (101117425796690019278869664646474421552264081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa1e892927f3de9a
  have hBridge2 : q11EdgeS004G018082P05AtanP1 = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16ca1e009ecd56a2
  have hBridge3 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge10 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10055716075779487683241 : Int) * (10055716075779487683241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (101117425796690019278869664646474421552264081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05AtanP1 * (q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (101117425796690019278869664646474421552264081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101117425796690019278869664646474421552264081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (101117425796690019278869664646474421552264081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P05AtanP1 * (q11EdgeS004G018082P05AtanDown ^ 2)) = q11EdgeS004G018082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05AtanDown ^ 2) 1 q11EdgeS004G018082P05AtanP1 q11EdgeS004G018082P05AtanP2 q11EdgeS004G018082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db0eb93701fe1120 : q11EdgeS004G018082P05AtanP3 = N3.frac (1016808124125215296624145226429325773279903322111142002496909966521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanP3_exact : (q11EdgeS004G018082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P05AtanP3 = N3.frac (1016808124125215296624145226429325773279903322111142002496909966521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db0eb93701fe1120
  have hBridge2 : q11EdgeS004G018082P05AtanP2 = N3.frac (101117425796690019278869664646474421552264081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa1e892927f3de9a
  have hBridge3 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge10 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101117425796690019278869664646474421552264081 : Int) * (10055716075779487683241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1016808124125215296624145226429325773279903322111142002496909966521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05AtanP2 * (q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (1016808124125215296624145226429325773279903322111142002496909966521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1016808124125215296624145226429325773279903322111142002496909966521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1016808124125215296624145226429325773279903322111142002496909966521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P05AtanP2 * (q11EdgeS004G018082P05AtanDown ^ 2)) = q11EdgeS004G018082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05AtanDown ^ 2) 2 q11EdgeS004G018082P05AtanP2 q11EdgeS004G018082P05AtanP3 q11EdgeS004G018082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8a7a91f40a0a3c6 : q11EdgeS004G018082P05AtanP4 = N3.frac (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanP4_exact : (q11EdgeS004G018082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P05AtanP4 = N3.frac (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8a7a91f40a0a3c6
  have hBridge2 : q11EdgeS004G018082P05AtanP3 = N3.frac (1016808124125215296624145226429325773279903322111142002496909966521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db0eb93701fe1120
  have hBridge3 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge10 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1016808124125215296624145226429325773279903322111142002496909966521 : Int) * (10055716075779487683241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05AtanP3 * (q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P05AtanP3 * (q11EdgeS004G018082P05AtanDown ^ 2)) = q11EdgeS004G018082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05AtanDown ^ 2) 3 q11EdgeS004G018082P05AtanP3 q11EdgeS004G018082P05AtanP4 q11EdgeS004G018082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_439db62ea938e013 : q11EdgeS004G018082P05AtanP5 = N3.frac (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanP5_exact : (q11EdgeS004G018082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P05AtanP5 = N3.frac (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_439db62ea938e013
  have hBridge2 : q11EdgeS004G018082P05AtanP4 = N3.frac (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8a7a91f40a0a3c6
  have hBridge3 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge10 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10224733799749112180074301617895775600673853820434516233492741136812013312139817162774561 : Int) * (10055716075779487683241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05AtanP4 * (q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P05AtanP4 * (q11EdgeS004G018082P05AtanDown ^ 2)) = q11EdgeS004G018082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05AtanDown ^ 2) 4 q11EdgeS004G018082P05AtanP4 q11EdgeS004G018082P05AtanP5 q11EdgeS004G018082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1418aa3d51e0b5d0 : q11EdgeS004G018082P05AtanP6 = N3.frac (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanP6_exact : (q11EdgeS004G018082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P05AtanP6 = N3.frac (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1418aa3d51e0b5d0
  have hBridge2 : q11EdgeS004G018082P05AtanP5 = N3.frac (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_439db62ea938e013
  have hBridge3 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100278193421 : Int) * (100278193421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055716075779487683241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P05AtanDown ^ 2) = (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanDown) := pow_two q11EdgeS004G018082P05AtanDown
  have hBridge10 : (q11EdgeS004G018082P05AtanDown ^ 2) = N3.frac (10055716075779487683241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102817020040703032377473831753765790553663488842713605846915008328050198714322484968489761709248547341460832201 : Int) * (10055716075779487683241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P05AtanP5 * (q11EdgeS004G018082P05AtanDown ^ 2)) = N3.frac (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P05AtanP5 * (q11EdgeS004G018082P05AtanDown ^ 2)) = q11EdgeS004G018082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P05AtanDown ^ 2) 5 q11EdgeS004G018082P05AtanP5 q11EdgeS004G018082P05AtanP6 q11EdgeS004G018082P05AtanP5_exact hBridge19
def q11EdgeS004G018082P05AtanSeries : QI := ⟨((2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957 : Rat) / (6435 * 2 ^ 520)), ((2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G018082P05AtanShifted : QI := ⟨((1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709 : Rat) / (613689422607421875 * 2 ^ 520)), ((233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G018082P05AtanPositive : QI := ⟨((428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593 : Rat) / (122737884521484375 * 2 ^ 520)), ((2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G018082P05AtanValue : QI := ⟨((1117321350505 : Rat) / 1099511627776), ((1117321350507 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e7fe98bdaeeb558 : q11EdgeS004G018082P05AtanSeries.lo = N3.frac (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fec43b3e65778f02 : q11EdgeS004G018082P05AtanSeries.hi = N3.frac (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanSeries_exact : atser q11EdgeS004G018082P05AtanRatio = q11EdgeS004G018082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P05AtanRatio q11EdgeS004G018082P05AtanDown q11EdgeS004G018082P05AtanUp q11EdgeS004G018082P05AtanH0 q11EdgeS004G018082P05AtanP6 q11EdgeS004G018082P05AtanSeries
    q11EdgeS004G018082P05AtanDown_exact q11EdgeS004G018082P05AtanUp_exact q11EdgeS004G018082P05AtanH0_exact q11EdgeS004G018082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P05AtanDown = N3.frac (100278193421) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P05AtanUp = N3.frac (50139096711) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082P05AtanH0 = N3.frac (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25b08f18d903e55a
  have hBridge7 : q11EdgeS004G018082P05AtanP6 = N3.frac (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1418aa3d51e0b5d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100278193421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100278193421 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (100278193421 : Int) * (1274687257421930271867630191701026071637046500910073862910206080116829032227055396215654309134646361539768459873360634448299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (127823335351040341609517335272294801415783551127431639352306283256925603970852903410995174239476194974918797002736134866493802746440879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanH0) = N3.frac (127823335351040341609517335272294801415783551127431639352306283256925603970852903410995174239476194974918797002736134866493802746440879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100278193421 : Int) * (1033898761287039237728680152086988591165403010952254348539173319268414268167221015142165275905652224913296506756713344911901340843441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (103677499962074027581372989010022738762304574935685942958799570905040632199228752128482019350016824757014542059273334191327528861967823877201661 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanP6) = N3.frac (103677499962074027581372989010022738762304574935685942958799570905040632199228752128482019350016824757014542059273334191327528861967823877201661) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (103677499962074027581372989010022738762304574935685942958799570905040632199228752128482019350016824757014542059273334191327528861967823877201661 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (103677499962074027581372989010022738762304574935685942958799570905040632199228752128482019350016824757014542059273334191327528861967823877201661 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanP6) / (13 : Rat)) = N3.frac (103677499962074027581372989010022738762304574935685942958799570905040632199228752128482019350016824757014542059273334191327528861967823877201661) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((127823335351040341609517335272294801415783551127431639352306283256925603970852903410995174239476194974918797002736134866493802746440879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (103677499962074027581372989010022738762304574935685942958799570905040632199228752128482019350016824757014542059273334191327528861967823877201661 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanH0) - ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanP6) / (13 : Rat))) = N3.frac (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((127823335351040341609517335272294801415783551127431639352306283256925603970852903410995174239476194974918797002736134866493802746440879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (103677499962074027581372989010022738762304574935685942958799570905040632199228752128482019350016824757014542059273334191327528861967823877201661 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2008876095916767952127722081544380879888744043425676691979908452957694583338616897346475428638283556372781723913449795254292885335024491306185602195188757015347 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanH0) + ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanP6) / (13 : Rat))) = N3.frac (2008876095916767952127722081544380879888744043425676691979908452957694583338616897346475428638283556372781723913449795254292885335024491306185602195188757015347) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50139096711 : Int) * 1099511627776 - (100278193421 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G018082P05AtanUp - q11EdgeS004G018082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2008876095916767952127722081544380879888744043425676691979908452957694583338616897346475428638283556372781723913449795254292885335024491306185602195188757015347 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanH0) + ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P05AtanUp - q11EdgeS004G018082P05AtanDown)) = N3.frac (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082P05AtanSeries.lo = N3.frac (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7fe98bdaeeb558
  have hBridge52 : q11EdgeS004G018082P05AtanSeries.hi = N3.frac (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fec43b3e65778f02
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanH0) - ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanP6) / (13 : Rat))) = q11EdgeS004G018082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanH0) + ((q11EdgeS004G018082P05AtanDown * q11EdgeS004G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P05AtanUp - q11EdgeS004G018082P05AtanDown)) = q11EdgeS004G018082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4e6585bd3dac9a04 : q11EdgeS004G018082P05AtanShifted.lo = N3.frac (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0cb348df8dcd6b0 : q11EdgeS004G018082P05AtanShifted.hi = N3.frac (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanShifted_exact : atanS q11EdgeS004G018082P05AtanReduced = q11EdgeS004G018082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P05AtanReduced q11EdgeS004G018082P05AtanRatio q11EdgeS004G018082P05AtanIndex q11EdgeS004G018082P05AtanSeries q11EdgeS004G018082P05AtanShifted
    q11EdgeS004G018082P05AtanIndex_exact q11EdgeS004G018082P05AtanRatio_exact q11EdgeS004G018082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P05AtanSeries.lo = N3.frac (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7fe98bdaeeb558
  have hBridge9 : q11EdgeS004G018082P05AtanSeries.hi = N3.frac (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fec43b3e65778f02
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2008876095916665311402759628257075320629624120914302010450722123874165371763420907120598192173676359173625207256940350857654204734175077052612254049550327370957 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G018082P05AtanSeries.lo) = N3.frac (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2008876095936856404049005491553321458062463068603168921027957542313473258373806164485780620403757726145995294747863281556059136953356699029681822311134734297907 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G018082P05AtanSeries.hi) = N3.frac (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P05AtanShifted.lo = N3.frac (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6585bd3dac9a04
  have hBridge21 : q11EdgeS004G018082P05AtanShifted.hi = N3.frac (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0cb348df8dcd6b0
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G018082P05AtanSeries.lo) = q11EdgeS004G018082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G018082P05AtanSeries.hi) = q11EdgeS004G018082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_32378595ba663766 : q11EdgeS004G018082P05AtanPositive.lo = N3.frac (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9f6d09bd45a3c28 : q11EdgeS004G018082P05AtanPositive.hi = N3.frac (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P05AtanPositive_exact : atanP q11EdgeS004G018082P05AtanMagnitude = q11EdgeS004G018082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P05AtanMagnitude q11EdgeS004G018082P05AtanReduced q11EdgeS004G018082P05AtanShifted q11EdgeS004G018082P05AtanPositive
    q11EdgeS004G018082P05AtanReduced_exact q11EdgeS004G018082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P05AtanMagnitude = N3.frac (866920374514319538277) (537013985387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt7 : (1 : Int) * 537013985387500000000 < (866920374514319538277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329906389126819538276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P05AtanShifted.lo = N3.frac (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6585bd3dac9a04
  have hBridge24 : q11EdgeS004G018082P05AtanShifted.hi = N3.frac (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0cb348df8dcd6b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (233644225831445378733285100242070147187029559587025970843431541100828052943004479494225105189108491125912968408911837254215254778881607143111064600653499145505262264383942183 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P05AtanShifted.hi) = N3.frac (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1168221129155301321016628695850728126396993843094478218736868262820203290021236544700786331321341317579478398798218323927379261651033810896581399486233585431237157561388603709 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P05AtanShifted.lo) = N3.frac (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P05AtanPositive.lo = N3.frac (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32378595ba663766
  have hBridge46 : q11EdgeS004G018082P05AtanPositive.hi = N3.frac (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f6d09bd45a3c28
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P05AtanShifted.hi) = q11EdgeS004G018082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P05AtanShifted.lo) = q11EdgeS004G018082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P05AtanValue_exact : atanI q11EdgeS004G018082P05AtanArgument = q11EdgeS004G018082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P05AtanArgument q11EdgeS004G018082P05AtanMagnitude q11EdgeS004G018082P05AtanPositive q11EdgeS004G018082P05AtanValue
    q11EdgeS004G018082P05AtanMagnitude_exact q11EdgeS004G018082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P05AtanArgument = N3.frac (866920374514319538277) (537013985387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (537013985387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537013985387499999999 rfl
  have hInt7 : (0 : Int) * 537013985387500000000 ≤ (866920374514319538277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 866920374514319538277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P05AtanPositive.lo = N3.frac (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32378595ba663766
  have hBridge10 : q11EdgeS004G018082P05AtanPositive.hi = N3.frac (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f6d09bd45a3c28
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1117321350505 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54419933248592937226264082084809696175266915549393780752785565986131554018238529320281577848889876097332545196612063425953374553666377266119255495838449142011596069475975168 rfl
  have hInt13 : (428109287838854533551656860554084094439525663668171930810505096804103865747986996294592207602316861773706369476741108300362722805682167011377614598735499258594306870820229593 : Int) * 1099511627776 < ((1117321350505 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 366865437987640521444433431896902314715014915776348657653714033087840865579043085893195283033453988927986571050604917712932886363789072819844126004914242057988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P05AtanPositive.lo) = N3.frac (1117321350505) 1099511627776 := root129_rdn_cert (1117321350505 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1117321350507 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 282862340221032556535316808218333010145517149338497783283960581919542647483581476090695264116176612685965522312716140866213753660390289038903270638190611400714298463119998975 rfl
  have hInt17 : (2140546439196198240418613242410948918202549711031054089805071972487599864393883324220149543125717487298955212152105000471143604177965484404334153033647792841409772652151072451 : Int) * 1099511627776 ≤ (1117321350507 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1823564515960134736818170761690227044305892007290214408748537413450319450502826599976689040295542712440630058923368764828217550926886961390913636865572844599285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G018082P05AtanPositive.hi) = N3.frac (1117321350507) 1099511627776 := root129_rup_cert (1117321350507 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P05AtanValue.lo = N3.frac (1117321350505) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082P05AtanValue.hi = N3.frac (1117321350507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1117321350505 : Int) * 1099511627776 = (1117321350505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P05AtanPositive.lo) = q11EdgeS004G018082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1117321350507 : Int) * 1099511627776 = (1117321350507 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P05AtanPositive.hi) = q11EdgeS004G018082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P05 : EV := ⟨⟨((-8452759561 : Rat) / 549755813888), ((-16905519119 : Rat) / 1099511627776)⟩, ⟨((393482988271 : Rat) / 1099511627776), ((786965976543 : Rat) / 2199023255552)⟩, ⟨((1117321350505 : Rat) / 1099511627776), ((1117321350507 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082P05AtU_exact : edge q11EdgeS004G018082P05U q11EdgeS004G018082Y = q11EdgeS004G018082P05 := by
  refine q11Edge082_exact q11EdgeS004G018082P05U q11EdgeS004G018082Y q11EdgeS004G018082P05LogArgument q11EdgeS004G018082P05AtanArgument q11EdgeS004G018082P05LogValue q11EdgeS004G018082P05AtanValue q11EdgeS004G018082P05
    q11EdgeS004G018082P05LogArgument_exact q11EdgeS004G018082P05AtanArgument_exact q11EdgeS004G018082P05LogValue_exact q11EdgeS004G018082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P05U = N3.frac (866920374514319538277) (712987344406633302500) := rfl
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
  have hInt18 : (0 : Int) * 712987344406633302500 ≤ (866920374514319538277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 866920374514319538277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P05LogValue.lo = N3.frac (393482988271) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G018082P05LogValue.hi = N3.frac (786965976543) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (393482988271 : Int) * (1099511627776 : Int) = (393482988271 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.lo) = N3.frac (393482988271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (786965976543 : Int) * (2199023255552 : Int) = (786965976543 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.hi) = N3.frac (786965976543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P05AtanValue.lo = N3.frac (1117321350505) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082P05AtanValue.hi = N3.frac (1117321350507) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((393482988271 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-706028639505 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.lo) - (1 : Rat)) = N3.frac (-706028639505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (156787575126444982256741122048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (866920374514319538277 : Int) * (-706028639505 : Int) * (156787575126444982256741122048000 : Int) = (-122414122515502019750110016366577 : Int) * 712987344406633302500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.lo) - (1 : Rat))) = N3.frac (-122414122515502019750110016366577) (156787575126444982256741122048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (1117321350505 : Int) * (4899611722701405695523160064 : Int) = (3750107446207711473410546875 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.lo) = N3.frac (3750107446207711473410546875) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (156787575126444982256741122048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (156787575126444982256741122048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-122414122515502019750110016366577 : Int) * 4899611722701405695523160064 + (3750107446207711473410546875 : Int) * 156787575126444982256741122048000) * (156787575126444982256741122048000 : Int) = (-2410684236855252600972516366577 : Int) * 156787575126444982256741122048000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.lo)) = N3.frac (-2410684236855252600972516366577) (156787575126444982256741122048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((786965976543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1412057279009 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1412057279009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (712987344406633302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (120605827020342294043647016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (866920374514319538277 : Int) * (-1412057279009 : Int) * (120605827020342294043647016960000 : Int) = (-94164709627242559778968141855961 : Int) * 712987344406633302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.hi) - (1 : Rat))) = N3.frac (-94164709627242559778968141855961) (120605827020342294043647016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (1117321350507 : Int) * (4899611722701405695523160064 : Int) = (3750107446214424148227890625 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.hi) = N3.frac (3750107446214424148227890625) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (120605827020342294043647016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-94164709627242559778968141855961 : Int) * 4899611722701405695523160064 + (3750107446214424148227890625 : Int) * 120605827020342294043647016960000) * (1567875751264449822567411220480000 : Int) = (-24106842365537549693660844127493 : Int) * 120605827020342294043647016960000 * 4899611722701405695523160064 := rfl
  have hBridge77 : ((q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.hi)) = N3.frac (-24106842365537549693660844127493) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (156787575126444982256741122048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-16905519122 : Int) * 156787575126444982256741122048000 ≤ (-2410684236855252600972516366577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73464096831338481332321410613248 rfl
  have hInt80 : (-2410684236855252600972516366577 : Int) * 1099511627776 < ((-16905519122 : Int)+1) * 156787575126444982256741122048000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83323478295106500924419711434751 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.lo))) = N3.frac (-16905519122) 1099511627776 := root129_rdn_cert (-16905519122 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1567875751264449822567411220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-16905519119 : Int)-1) * 1567875751264449822567411220480000 < (-24106842365537549693660844127493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913890982766453001633136673554431 rfl
  have hInt84 : (-24106842365537549693660844127493 : Int) * 1099511627776 ≤ (-16905519119 : Int) * 1567875751264449822567411220480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653984768497996820934274546925568 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.hi))) = N3.frac (-16905519119) 1099511627776 := root129_rup_cert (-16905519119 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P05.g.lo = N3.frac (-8452759561) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-16905519122 : Int) * 549755813888 = (-8452759561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.lo))) = q11EdgeS004G018082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P05.g.hi = N3.frac (-16905519119) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-16905519119 : Int) * 1099511627776 = (-16905519119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P05AtanValue.hi))) = q11EdgeS004G018082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P05.l.lo = N3.frac (393482988271) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (393482988271 : Int) * 1099511627776 = (393482988271 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.lo) = q11EdgeS004G018082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P05.l.hi = N3.frac (786965976543) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (786965976543 : Int) * 2199023255552 = (786965976543 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P05LogValue.hi) = q11EdgeS004G018082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P05.a.lo = N3.frac (1117321350505) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1117321350505 : Int) * 1099511627776 = (1117321350505 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082P05AtanValue.lo = q11EdgeS004G018082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P05.a.hi = N3.frac (1117321350507) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1117321350507 : Int) * 1099511627776 = (1117321350507 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082P05AtanValue.hi = q11EdgeS004G018082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P05_exact : edge (q11EdgeS004G018082X - pinnedEdge 5) q11EdgeS004G018082Y = q11EdgeS004G018082P05 := by
  rw [q11EdgeS004G018082P05U_exact]
  exact q11EdgeS004G018082P05AtU_exact

end Li2Lean.P0.Q11Data
end
