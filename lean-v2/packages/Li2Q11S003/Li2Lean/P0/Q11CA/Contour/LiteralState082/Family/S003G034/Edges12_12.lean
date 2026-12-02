/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G034.Coordinates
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
def q11EdgeS003G034082F03U : Rat := ((7576392139188714767829 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082F03LogArgument : Rat := ((57780161230365368848121929656058753373373241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082F03AtanArgument : Rat := ((7576392139188714767829 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082F03U_exact : q11EdgeS003G034082X + frequencyEdge 3 = q11EdgeS003G034082F03U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 2 + (7 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (7576392139188714767829 : Int) * 1307732443485794605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G034082X + frequencyEdge 3) = N3.frac (7576392139188714767829) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082F03U = N3.frac (7576392139188714767829) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7576392139188714767829 : Int) * 1307732443485794605000 = (7576392139188714767829 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X + frequencyEdge 3) = q11EdgeS003G034082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082F03LogArgument_exact : q11EdgeS003G034082F03U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082F03LogArgument := by
  have hBridge1 : q11EdgeS003G034082F03U = N3.frac (7576392139188714767829) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7576392139188714767829 : Int) * (7576392139188714767829 : Int) * (1710164143745326980421736428247106025000000 : Int) = (57401717846760549488021304656058753373373241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082F03U * q11EdgeS003G034082F03U) = N3.frac (57401717846760549488021304656058753373373241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03U ^ 2) = (q11EdgeS003G034082F03U * q11EdgeS003G034082F03U) := pow_two q11EdgeS003G034082F03U
  have hBridge8 : (q11EdgeS003G034082F03U ^ 2) = N3.frac (57401717846760549488021304656058753373373241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57401717846760549488021304656058753373373241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (57780161230365368848121929656058753373373241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082F03U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (57780161230365368848121929656058753373373241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082F03LogArgument = N3.frac (57780161230365368848121929656058753373373241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57780161230365368848121929656058753373373241 : Int) * 1710164143745326980421736428247106025000000 = (57780161230365368848121929656058753373373241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082F03U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082F03AtanArgument_exact : q11EdgeS003G034082F03U / q11EdgeS003G034082Y = q11EdgeS003G034082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G034082F03U = N3.frac (7576392139188714767829) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7576392139188714767829 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (7576392139188714767829 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082F03U / q11EdgeS003G034082Y) = N3.frac (7576392139188714767829) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082F03AtanArgument = N3.frac (7576392139188714767829) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7576392139188714767829 : Int) * 615177522025000000000 = (7576392139188714767829 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082F03U / q11EdgeS003G034082Y) = q11EdgeS003G034082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082F03LogK : Int := 5
def q11EdgeS003G034082F03LogDown : Rat := ((580444640357 : Rat) / 549755813888)
def q11EdgeS003G034082F03LogUp : Rat := ((1160889280715 : Rat) / 1099511627776)
def q11EdgeS003G034082F03LogY : Rat := ((30688826469 : Rat) / 1130200454245)
theorem q11EdgeS003G034082F03LogK_exact : logRed q11EdgeS003G034082F03LogArgument = q11EdgeS003G034082F03LogK := by
  have hBridge1 : q11EdgeS003G034082F03LogArgument = N3.frac (57780161230365368848121929656058753373373241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-71750517617983633162742969984222424139639 : Int) * 57780161230365368848121929656058753373373241 + (2424186293164757241524299523838638425469786 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082F03LogArgument.num = (57780161230365368848121929656058753373373241 : Int) ∧ q11EdgeS003G034082F03LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (-71750517617983633162742969984222424139639) (2424186293164757241524299523838638425469786) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 57780161230365368848121929656058753373373241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57780161230365368848121929656058753373373241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57780161230365368848121929656058753373373241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54725252599850463373495565703907392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57780161230365368848121929656058753373373241 : Int) * 1 * (54725252599850463373495565703907392800000000 : Int) = (57780161230365368848121929656058753373373241 : Int) * 1710164143745326980421736428247106025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082F03LogArgument / pow2z (5 : Int)) = N3.frac (57780161230365368848121929656058753373373241) (54725252599850463373495565703907392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (54725252599850463373495565703907392800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54725252599850463373495565703907392799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57780161230365368848121929656058753373373241 : Int) * 3 ≤ (4 : Int) * 54725252599850463373495565703907392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45560526708305746949616473847453311079880277 rfl
  have hBridge42 : (q11EdgeS003G034082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (54725252599850463373495565703907392800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54725252599850463373495565703907392799999999 rfl
  have hInt45 : (2 : Int) * 54725252599850463373495565703907392800000000 ≤ (57780161230365368848121929656058753373373241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63889978491395179797374657560361474520119723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G034082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57780161230365368848121929656058753373373241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G034082F03LogDown_exact : rdn (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK) = q11EdgeS003G034082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogArgument = N3.frac (57780161230365368848121929656058753373373241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54725252599850463373495565703907392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57780161230365368848121929656058753373373241 : Int) * 1 * (54725252599850463373495565703907392800000000 : Int) = (57780161230365368848121929656058753373373241 : Int) * 1710164143745326980421736428247106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK) = N3.frac (57780161230365368848121929656058753373373241) (54725252599850463373495565703907392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54725252599850463373495565703907392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160889280714 : Int) * 54725252599850463373495565703907392800000000 ≤ (57780161230365368848121929656058753373373241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26390731800315794777747415391880848710742016 rfl
  have hInt18 : (57780161230365368848121929656058753373373241 : Int) * 1099511627776 < ((1160889280714 : Int)+1) * 54725252599850463373495565703907392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28334520799534668595748150312026544089257983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK)) = N3.frac (1160889280714) 1099511627776 := root129_rdn_cert (1160889280714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F03LogDown = N3.frac (580444640357) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160889280714 : Int) * 549755813888 = (580444640357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK)) = q11EdgeS003G034082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F03LogUp_exact : rup (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK) = q11EdgeS003G034082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogArgument = N3.frac (57780161230365368848121929656058753373373241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54725252599850463373495565703907392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57780161230365368848121929656058753373373241 : Int) * 1 * (54725252599850463373495565703907392800000000 : Int) = (57780161230365368848121929656058753373373241 : Int) * 1710164143745326980421736428247106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK) = N3.frac (57780161230365368848121929656058753373373241) (54725252599850463373495565703907392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54725252599850463373495565703907392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160889280715 : Int)-1) * 54725252599850463373495565703907392800000000 < (57780161230365368848121929656058753373373241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26390731800315794777747415391880848710742015 rfl
  have hInt18 : (57780161230365368848121929656058753373373241 : Int) * 1099511627776 ≤ (1160889280715 : Int) * 54725252599850463373495565703907392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28334520799534668595748150312026544089257984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK)) = N3.frac (1160889280715) 1099511627776 := root129_rup_cert (1160889280715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F03LogUp = N3.frac (1160889280715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160889280715 : Int) * 1099511627776 = (1160889280715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082F03LogArgument / pow2z q11EdgeS003G034082F03LogK)) = q11EdgeS003G034082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F03LogY_exact : logCoordinate q11EdgeS003G034082F03LogDown = q11EdgeS003G034082F03LogY := by
  have hBridge1 : q11EdgeS003G034082F03LogDown = N3.frac (580444640357) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580444640357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30688826469 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082F03LogDown - (1 : Rat)) = N3.frac (30688826469) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580444640357 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1130200454245 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082F03LogDown + (1 : Rat)) = N3.frac (1130200454245) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30688826469 : Int) * 549755813888 * (1130200454245 : Int) = (30688826469 : Int) * 549755813888 * (1130200454245 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082F03LogDown - (1 : Rat)) / (q11EdgeS003G034082F03LogDown + (1 : Rat))) = N3.frac (30688826469) (1130200454245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082F03LogDown = ((q11EdgeS003G034082F03LogDown - (1 : Rat)) / (q11EdgeS003G034082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082F03LogDown = N3.frac (30688826469) (1130200454245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt23 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30688826469 : Int) * 1130200454245 = (30688826469 : Int) * 1130200454245 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082F03LogDown = q11EdgeS003G034082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082F03LogH0 : Rat := ((37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276 : Rat) / 37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875)
def q11EdgeS003G034082F03LogH1 : Rat := ((29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123 : Rat) / 87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625)
def q11EdgeS003G034082F03LogH2 : Rat := ((4587587257547476094528693053078823214347522951319756115884375048561338656 : Rat) / 22925855472206043839359850269348091596688629031395685005248654561975171875)
def q11EdgeS003G034082F03LogH3 : Rat := ((17958238111111614195033857466432669333965819067847 : Rat) / 125635576004480196749284479691277686272564102048125)
def q11EdgeS003G034082F03LogH4 : Rat := ((14059359971162047278791924 : Rat) / 126457953610784829513482475)
def q11EdgeS003G034082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F03LogP1 : Rat := ((941804070044395007961 : Rat) / 1277353066775604338520025)
def q11EdgeS003G034082F03LogP2 : Rat := ((886994906352187698372675319271857253377521 : Rat) / 1631630857201041516224473762224385536007326000625)
def q11EdgeS003G034082F03LogP3 : Rat := ((835375412911137373660189814817805785233912843797420638933444681 : Rat) / 2084168679291458530850895479031644690608057184672335000477150414725015625)
def q11EdgeS003G034082F03LogP4 : Rat := ((786759963894726224948891170457164555540452621913696430197085298422367653162148105441 : Rat) / 2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625)
def q11EdgeS003G034082F03LogP5 : Rat := ((740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801 : Rat) / 3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625)
def q11EdgeS003G034082F03LogP6 : Rat := ((697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761 : Rat) / 4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625)
theorem q11EdgeS003G034082F03LogH6_exact : hsum (q11EdgeS003G034082F03LogY ^ 2) 6 0 = q11EdgeS003G034082F03LogH6 := by
  have hBridge1 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt2 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge6 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge8 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082F03LogH5_exact : hsum (q11EdgeS003G034082F03LogY ^ 2) 5 1 = q11EdgeS003G034082F03LogH5 := by
  have hBridge1 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt2 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge6 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge8 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (941804070044395007961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1277353066775604338520025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH6)) = q11EdgeS003G034082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 5 0 q11EdgeS003G034082F03LogH6 q11EdgeS003G034082F03LogH5 q11EdgeS003G034082F03LogH6_exact hBridge32
theorem q11EdgeS003G034082F03LogH4_exact : hsum (q11EdgeS003G034082F03LogY ^ 2) 4 2 = q11EdgeS003G034082F03LogH4 := by
  have hBridge1 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt2 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge6 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge8 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogH4 = N3.frac (14059359971162047278791924) (126457953610784829513482475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14050883734531647723720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (941804070044395007961 : Int) * (1 : Int) * (14050883734531647723720275 : Int) = (941804070044395007961 : Int) * 1277353066775604338520025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH5) = N3.frac (941804070044395007961) (14050883734531647723720275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14050883734531647723720275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126457953610784829513482475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14050883734531647723720275 + (941804070044395007961 : Int) * 9) * (126457953610784829513482475 : Int) = (14059359971162047278791924 : Int) * 9 * 14050883734531647723720275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH5)) = N3.frac (14059359971162047278791924) (126457953610784829513482475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126457953610784829513482475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126457953610784829513482475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14059359971162047278791924 : Int) * 126457953610784829513482475 = (14059359971162047278791924 : Int) * 126457953610784829513482475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH5)) = q11EdgeS003G034082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 4 1 q11EdgeS003G034082F03LogH5 q11EdgeS003G034082F03LogH4 q11EdgeS003G034082F03LogH5_exact hBridge32
theorem q11EdgeS003G034082F03LogH3_exact : hsum (q11EdgeS003G034082F03LogY ^ 2) 3 3 = q11EdgeS003G034082F03LogH3 := by
  have hBridge1 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt2 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge6 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge8 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogH3 = N3.frac (17958238111111614195033857466432669333965819067847) (125635576004480196749284479691277686272564102048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F03LogH4 = N3.frac (14059359971162047278791924) (126457953610784829513482475) := rfl
  have hInt19 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126457953610784829513482475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17947939429211456678469211384468240896080586006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (941804070044395007961 : Int) * (14059359971162047278791924 : Int) * (17947939429211456678469211384468240896080586006875 : Int) = (1471240271451073794949440280632633983604722996 : Int) * 1277353066775604338520025 * 126457953610784829513482475 := rfl
  have hBridge23 : ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH4) = N3.frac (1471240271451073794949440280632633983604722996) (17947939429211456678469211384468240896080586006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17947939429211456678469211384468240896080586006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125635576004480196749284479691277686272564102048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17947939429211456678469211384468240896080586006875 + (1471240271451073794949440280632633983604722996 : Int) * 7) * (125635576004480196749284479691277686272564102048125 : Int) = (17958238111111614195033857466432669333965819067847 : Int) * 7 * 17947939429211456678469211384468240896080586006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH4)) = N3.frac (17958238111111614195033857466432669333965819067847) (125635576004480196749284479691277686272564102048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125635576004480196749284479691277686272564102048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125635576004480196749284479691277686272564102048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17958238111111614195033857466432669333965819067847 : Int) * 125635576004480196749284479691277686272564102048125 = (17958238111111614195033857466432669333965819067847 : Int) * 125635576004480196749284479691277686272564102048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH4)) = q11EdgeS003G034082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 3 2 q11EdgeS003G034082F03LogH4 q11EdgeS003G034082F03LogH3 q11EdgeS003G034082F03LogH4_exact hBridge32
theorem q11EdgeS003G034082F03LogH2_exact : hsum (q11EdgeS003G034082F03LogY ^ 2) 2 4 = q11EdgeS003G034082F03LogH2 := by
  have hBridge1 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt2 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge6 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge8 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogH2 = N3.frac (4587587257547476094528693053078823214347522951319756115884375048561338656) (22925855472206043839359850269348091596688629031395685005248654561975171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F03LogH3 = N3.frac (17958238111111614195033857466432669333965819067847) (125635576004480196749284479691277686272564102048125) := rfl
  have hInt19 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125635576004480196749284479691277686272564102048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (941804070044395007961 : Int) * (17958238111111614195033857466432669333965819067847 : Int) * (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) = (2416163106267326656722999209204895009797145040619114834644136166304281 : Int) * 1277353066775604338520025 * 125635576004480196749284479691277686272564102048125 := rfl
  have hBridge23 : ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH3) = N3.frac (2416163106267326656722999209204895009797145040619114834644136166304281) (22925855472206043839359850269348091596688629031395685005248654561975171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22925855472206043839359850269348091596688629031395685005248654561975171875 + (2416163106267326656722999209204895009797145040619114834644136166304281 : Int) * 5) * (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) = (4587587257547476094528693053078823214347522951319756115884375048561338656 : Int) * 5 * 22925855472206043839359850269348091596688629031395685005248654561975171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH3)) = N3.frac (4587587257547476094528693053078823214347522951319756115884375048561338656) (22925855472206043839359850269348091596688629031395685005248654561975171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4587587257547476094528693053078823214347522951319756115884375048561338656 : Int) * 22925855472206043839359850269348091596688629031395685005248654561975171875 = (4587587257547476094528693053078823214347522951319756115884375048561338656 : Int) * 22925855472206043839359850269348091596688629031395685005248654561975171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH3)) = q11EdgeS003G034082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 2 3 q11EdgeS003G034082F03LogH3 q11EdgeS003G034082F03LogH2 q11EdgeS003G034082F03LogH3_exact hBridge32
theorem q11EdgeS003G034082F03LogH1_exact : hsum (q11EdgeS003G034082F03LogY ^ 2) 1 5 = q11EdgeS003G034082F03LogH1 := by
  have hBridge1 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt2 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge6 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge8 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogH1 = N3.frac (29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123) (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F03LogH2 = N3.frac (4587587257547476094528693053078823214347522951319756115884375048561338656) (22925855472206043839359850269348091596688629031395685005248654561975171875) := rfl
  have hInt19 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22925855472206043839359850269348091596688629031395685005248654561975171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29284411795876660850462780242412333581779010151320676945215830793717823152194083493136732504296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (941804070044395007961 : Int) * (4587587257547476094528693053078823214347522951319756115884375048561338656 : Int) * (29284411795876660850462780242412333581779010151320676945215830793717823152194083493136732504296875 : Int) = (4320608350842017176875430207722420250717339262132828072191766858362781659705520311229937040416 : Int) * 1277353066775604338520025 * 22925855472206043839359850269348091596688629031395685005248654561975171875 := rfl
  have hBridge23 : ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH2) = N3.frac (4320608350842017176875430207722420250717339262132828072191766858362781659705520311229937040416) (29284411795876660850462780242412333581779010151320676945215830793717823152194083493136732504296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29284411795876660850462780242412333581779010151320676945215830793717823152194083493136732504296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29284411795876660850462780242412333581779010151320676945215830793717823152194083493136732504296875 + (4320608350842017176875430207722420250717339262132828072191766858362781659705520311229937040416 : Int) * 3) * (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 : Int) = (29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123 : Int) * 3 * 29284411795876660850462780242412333581779010151320676945215830793717823152194083493136732504296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH2)) = N3.frac (29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123) (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123 : Int) * 87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 = (29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123 : Int) * 87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH2)) = q11EdgeS003G034082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 1 4 q11EdgeS003G034082F03LogH2 q11EdgeS003G034082F03LogH1 q11EdgeS003G034082F03LogH2_exact hBridge32
theorem q11EdgeS003G034082F03LogH0_exact : hsum (q11EdgeS003G034082F03LogY ^ 2) 0 6 = q11EdgeS003G034082F03LogH0 := by
  have hBridge1 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt2 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge6 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge8 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F03LogH0 = N3.frac (37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276) (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F03LogH1 = N3.frac (29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123) (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625) := rfl
  have hInt19 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (941804070044395007961 : Int) * (29297373620929186901993406533035500842531162169107075429432406094292911497173200054070422315418123 : Int) * (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) = (9197461905934134180408541344902892785929299367364955019041509497149648994151677342810205482891971340769409874542892401 : Int) * 1277353066775604338520025 * 87853235387629982551388340727237000745337030453962030835647492381153469456582250479410197512890625 := rfl
  have hBridge23 : ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH1) = N3.frac (9197461905934134180408541344902892785929299367364955019041509497149648994151677342810205482891971340769409874542892401) (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 + (9197461905934134180408541344902892785929299367364955019041509497149648994151677342810205482891971340769409874542892401 : Int) * 1) * (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) = (37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276 : Int) * 1 * 37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH1)) = N3.frac (37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276) (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276 : Int) * 37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 = (37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276 : Int) * 37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F03LogY ^ 2) * q11EdgeS003G034082F03LogH1)) = q11EdgeS003G034082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 0 5 q11EdgeS003G034082F03LogH1 q11EdgeS003G034082F03LogH0 q11EdgeS003G034082F03LogH1_exact hBridge32
theorem q11EdgeS003G034082F03LogP0_exact : (q11EdgeS003G034082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F03LogP0 := by
  have hBridge1 : q11EdgeS003G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082F03LogP1_exact : (q11EdgeS003G034082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F03LogP1 := by
  have hBridge1 : q11EdgeS003G034082F03LogP1 = N3.frac (941804070044395007961) (1277353066775604338520025) := rfl
  have hBridge2 : q11EdgeS003G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt4 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge8 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge10 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (941804070044395007961 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1 * 1277353066775604338520025 := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogP0 * (q11EdgeS003G034082F03LogY ^ 2)) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (941804070044395007961 : Int) * 1277353066775604338520025 = (941804070044395007961 : Int) * 1277353066775604338520025 := rfl
  have hBridge19 : (q11EdgeS003G034082F03LogP0 * (q11EdgeS003G034082F03LogY ^ 2)) = q11EdgeS003G034082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 0 q11EdgeS003G034082F03LogP0 q11EdgeS003G034082F03LogP1 q11EdgeS003G034082F03LogP0_exact hBridge19
theorem q11EdgeS003G034082F03LogP2_exact : (q11EdgeS003G034082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F03LogP2 := by
  have hBridge1 : q11EdgeS003G034082F03LogP2 = N3.frac (886994906352187698372675319271857253377521) (1631630857201041516224473762224385536007326000625) := rfl
  have hBridge2 : q11EdgeS003G034082F03LogP1 = N3.frac (941804070044395007961) (1277353066775604338520025) := rfl
  have hBridge3 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt4 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge8 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge10 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge9.trans hBridge8
  have hInt11 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631630857201041516224473762224385536007326000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (941804070044395007961 : Int) * (941804070044395007961 : Int) * (1631630857201041516224473762224385536007326000625 : Int) = (886994906352187698372675319271857253377521 : Int) * 1277353066775604338520025 * 1277353066775604338520025 := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogP1 * (q11EdgeS003G034082F03LogY ^ 2)) = N3.frac (886994906352187698372675319271857253377521) (1631630857201041516224473762224385536007326000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631630857201041516224473762224385536007326000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631630857201041516224473762224385536007326000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (886994906352187698372675319271857253377521 : Int) * 1631630857201041516224473762224385536007326000625 = (886994906352187698372675319271857253377521 : Int) * 1631630857201041516224473762224385536007326000625 := rfl
  have hBridge19 : (q11EdgeS003G034082F03LogP1 * (q11EdgeS003G034082F03LogY ^ 2)) = q11EdgeS003G034082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 1 q11EdgeS003G034082F03LogP1 q11EdgeS003G034082F03LogP2 q11EdgeS003G034082F03LogP1_exact hBridge19
theorem q11EdgeS003G034082F03LogP3_exact : (q11EdgeS003G034082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F03LogP3 := by
  have hBridge1 : q11EdgeS003G034082F03LogP3 = N3.frac (835375412911137373660189814817805785233912843797420638933444681) (2084168679291458530850895479031644690608057184672335000477150414725015625) := rfl
  have hBridge2 : q11EdgeS003G034082F03LogP2 = N3.frac (886994906352187698372675319271857253377521) (1631630857201041516224473762224385536007326000625) := rfl
  have hBridge3 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt4 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge8 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge10 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge9.trans hBridge8
  have hInt11 : (1631630857201041516224473762224385536007326000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2084168679291458530850895479031644690608057184672335000477150414725015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (886994906352187698372675319271857253377521 : Int) * (941804070044395007961 : Int) * (2084168679291458530850895479031644690608057184672335000477150414725015625 : Int) = (835375412911137373660189814817805785233912843797420638933444681 : Int) * 1631630857201041516224473762224385536007326000625 * 1277353066775604338520025 := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogP2 * (q11EdgeS003G034082F03LogY ^ 2)) = N3.frac (835375412911137373660189814817805785233912843797420638933444681) (2084168679291458530850895479031644690608057184672335000477150414725015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2084168679291458530850895479031644690608057184672335000477150414725015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2084168679291458530850895479031644690608057184672335000477150414725015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (835375412911137373660189814817805785233912843797420638933444681 : Int) * 2084168679291458530850895479031644690608057184672335000477150414725015625 = (835375412911137373660189814817805785233912843797420638933444681 : Int) * 2084168679291458530850895479031644690608057184672335000477150414725015625 := rfl
  have hBridge19 : (q11EdgeS003G034082F03LogP2 * (q11EdgeS003G034082F03LogY ^ 2)) = q11EdgeS003G034082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 2 q11EdgeS003G034082F03LogP2 q11EdgeS003G034082F03LogP3 q11EdgeS003G034082F03LogP2_exact hBridge19
theorem q11EdgeS003G034082F03LogP4_exact : (q11EdgeS003G034082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F03LogP4 := by
  have hBridge1 : q11EdgeS003G034082F03LogP4 = N3.frac (786759963894726224948891170457164555540452621913696430197085298422367653162148105441) (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625) := rfl
  have hBridge2 : q11EdgeS003G034082F03LogP3 = N3.frac (835375412911137373660189814817805785233912843797420638933444681) (2084168679291458530850895479031644690608057184672335000477150414725015625) := rfl
  have hBridge3 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt4 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge8 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge10 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge9.trans hBridge8
  have hInt11 : (2084168679291458530850895479031644690608057184672335000477150414725015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (835375412911137373660189814817805785233912843797420638933444681 : Int) * (941804070044395007961 : Int) * (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 : Int) = (786759963894726224948891170457164555540452621913696430197085298422367653162148105441 : Int) * 2084168679291458530850895479031644690608057184672335000477150414725015625 * 1277353066775604338520025 := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogP3 * (q11EdgeS003G034082F03LogY ^ 2)) = N3.frac (786759963894726224948891170457164555540452621913696430197085298422367653162148105441) (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (786759963894726224948891170457164555540452621913696430197085298422367653162148105441 : Int) * 2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 = (786759963894726224948891170457164555540452621913696430197085298422367653162148105441 : Int) * 2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 := rfl
  have hBridge19 : (q11EdgeS003G034082F03LogP3 * (q11EdgeS003G034082F03LogY ^ 2)) = q11EdgeS003G034082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 3 q11EdgeS003G034082F03LogP3 q11EdgeS003G034082F03LogP4 q11EdgeS003G034082F03LogP3_exact hBridge19
theorem q11EdgeS003G034082F03LogP5_exact : (q11EdgeS003G034082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F03LogP5 := by
  have hBridge1 : q11EdgeS003G034082F03LogP5 = N3.frac (740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801) (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625) := rfl
  have hBridge2 : q11EdgeS003G034082F03LogP4 = N3.frac (786759963894726224948891170457164555540452621913696430197085298422367653162148105441) (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625) := rfl
  have hBridge3 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt4 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge8 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge10 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge9.trans hBridge8
  have hInt11 : (2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (786759963894726224948891170457164555540452621913696430197085298422367653162148105441 : Int) * (941804070044395007961 : Int) * (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 : Int) = (740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801 : Int) * 2662219254170605531860252749310212143798091831938243358655984617610711195654007590285157500390625 * 1277353066775604338520025 := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogP4 * (q11EdgeS003G034082F03LogY ^ 2)) = N3.frac (740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801) (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801 : Int) * 3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 = (740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801 : Int) * 3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 := rfl
  have hBridge19 : (q11EdgeS003G034082F03LogP4 * (q11EdgeS003G034082F03LogY ^ 2)) = q11EdgeS003G034082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 4 q11EdgeS003G034082F03LogP4 q11EdgeS003G034082F03LogP5 q11EdgeS003G034082F03LogP4_exact hBridge19
theorem q11EdgeS003G034082F03LogP6_exact : (q11EdgeS003G034082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F03LogP6 := by
  have hBridge1 : q11EdgeS003G034082F03LogP6 = N3.frac (697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761) (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625) := rfl
  have hBridge2 : q11EdgeS003G034082F03LogP5 = N3.frac (740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801) (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625) := rfl
  have hBridge3 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hInt4 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge8 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge10 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge9.trans hBridge8
  have hInt11 : (3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740973736144034425053103689646142839398307757413195907511487712264887317406916528349725396834914262415801 : Int) * (941804070044395007961 : Int) * (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 : Int) = (697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761 : Int) * 3400593928743885066824521343114007250837980468865994767885630792530836061874389670025442871046931152860494473671884765625 * 1277353066775604338520025 := rfl
  have hBridge15 : (q11EdgeS003G034082F03LogP5 * (q11EdgeS003G034082F03LogY ^ 2)) = N3.frac (697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761) (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761 : Int) * 4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 = (697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761 : Int) * 4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 := rfl
  have hBridge19 : (q11EdgeS003G034082F03LogP5 * (q11EdgeS003G034082F03LogY ^ 2)) = q11EdgeS003G034082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03LogY ^ 2) 5 q11EdgeS003G034082F03LogP5 q11EdgeS003G034082F03LogP6 q11EdgeS003G034082F03LogP5_exact hBridge19
def q11EdgeS003G034082F03LogPositive : QI := ⟨((1935171322157 : Rat) / 549755813888), ((967585661079 : Rat) / 274877906944)⟩
theorem q11EdgeS003G034082F03LogPositive_exact : logPos q11EdgeS003G034082F03LogArgument q11EdgeS003G034082F03LogK = q11EdgeS003G034082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082F03LogArgument q11EdgeS003G034082F03LogK q11EdgeS003G034082F03LogDown q11EdgeS003G034082F03LogUp q11EdgeS003G034082F03LogY q11EdgeS003G034082F03LogH0 q11EdgeS003G034082F03LogP6 q11EdgeS003G034082F03LogPositive
    q11EdgeS003G034082F03LogDown_exact q11EdgeS003G034082F03LogUp_exact q11EdgeS003G034082F03LogY_exact q11EdgeS003G034082F03LogH0_exact q11EdgeS003G034082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F03LogDown = N3.frac (580444640357) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082F03LogUp = N3.frac (1160889280715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082F03LogY = N3.frac (30688826469) (1130200454245) := rfl
  have hBridge7 : q11EdgeS003G034082F03LogH0 = N3.frac (37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276) (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875) := rfl
  have hBridge8 : q11EdgeS003G034082F03LogP6 = N3.frac (697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761) (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580444640357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580444640356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1130200454245 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130200454244 rfl
  have hInt15 : (0 : Int) * 1130200454245 ≤ (30688826469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30688826469 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G034082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30688826469 : Int) * (37415730678088669869250143315598982652003714456893307401760980227336346329612438047622681786999134652806208620265275314276 : Int) * (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 : Int) = (1148244865990702890212446567365797479400283408111025291700115987212065302605961187267505639349623263613134300233132950866325602371444 : Int) * 1130200454245 * 37406533216182735735069734774254079759217785157525942446741938717839196680618286370279871581516242681465439210390732421875 := rfl
  have hBridge21 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0) = N3.frac (1148244865990702890212446567365797479400283408111025291700115987212065302605961187267505639349623263613134300233132950866325602371444) (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1148244865990702890212446567365797479400283408111025291700115987212065302605961187267505639349623263613134300233132950866325602371444 : Int) * (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 : Int) = (2296489731981405780424893134731594958800566816222050583400231974424130605211922374535011278699246527226268600466265901732651204742888 : Int) * 1 * 42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) = N3.frac (2296489731981405780424893134731594958800566816222050583400231974424130605211922374535011278699246527226268600466265901732651204742888) (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4909318489573230745353571798879299151606722710971550017097558737433129852279907899479556768573135325690623044934728136747420753376078654117479646055908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30688826469 : Int) * (697852080496453262650129342783644782096281581672351594741949588246484910310169182347089755274035911628899316992771928487191761 : Int) * (4909318489573230745353571798879299151606722710971550017097558737433129852279907899479556768573135325690623044934728136747420753376078654117479646055908203125 : Int) = (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909 : Int) * 1130200454245 * 4343759083739502523538531228206672619772357584920349367327429106162710602901636953128188811589991687307422618982959278741004407776085156494140625 := rfl
  have hBridge31 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) = N3.frac (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909) (4909318489573230745353571798879299151606722710971550017097558737433129852279907899479556768573135325690623044934728136747420753376078654117479646055908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1130200454245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30688826469 : Int) * (30688826469 : Int) * (1277353066775604338520025 : Int) = (941804070044395007961 : Int) * 1130200454245 * 1130200454245 := rfl
  have hBridge36 : (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) = N3.frac (941804070044395007961) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G034082F03LogY ^ 2) = (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogY) := pow_two q11EdgeS003G034082F03LogY
  have hBridge38 : (q11EdgeS003G034082F03LogY ^ 2) = N3.frac (941804070044395007961) (1277353066775604338520025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1277353066775604338520025 - (941804070044395007961 : Int) * 1) * (1277353066775604338520025 : Int) = (1276411262705559943512064 : Int) * 1 * 1277353066775604338520025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2)) = N3.frac (1276411262705559943512064) (1277353066775604338520025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4909318489573230745353571798879299151606722710971550017097558737433129852279907899479556768573135325690623044934728136747420753376078654117479646055908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1277353066775604338520025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4905698804260777886779515527581706813805099842021363002477791687846817282715270215658418034363655893657768910259477967219750053254633488932614963200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1276411262705559943512064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909 : Int) * 1277353066775604338520025 * (4905698804260777886779515527581706813805099842021363002477791687846817282715270215658418034363655893657768910259477967219750053254633488932614963200000000000 : Int) = (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909 : Int) * 4909318489573230745353571798879299151606722710971550017097558737433129852279907899479556768573135325690623044934728136747420753376078654117479646055908203125 * (1276411262705559943512064 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))) = N3.frac (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909) (4905698804260777886779515527581706813805099842021363002477791687846817282715270215658418034363655893657768910259477967219750053254633488932614963200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4905698804260777886779515527581706813805099842021363002477791687846817282715270215658418034363655893657768910259477967219750053254633488932614963200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909 : Int) * (2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 : Int) = (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909 : Int) * 1 * 4905698804260777886779515527581706813805099842021363002477791687846817282715270215658418034363655893657768910259477967219750053254633488932614963200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2)))) = N3.frac (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909) (2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G034082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G034082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G034082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G034082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160889280715 : Int) * 549755813888 - (580444640357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G034082F03LogUp - q11EdgeS003G034082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160889280714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580444640357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160889280714 : Int) = (1 : Int) * 1099511627776 * (580444640357 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G034082F03LogUp - q11EdgeS003G034082F03LogDown) / q11EdgeS003G034082F03LogDown) = N3.frac (1) (1160889280714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26981343423434278377287335401699387475928049131117496513627854283157495054933986186121299189000107415117729006427128819708625292900484189129382297600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2296489731981405780424893134731594958800566816222050583400231974424130605211922374535011278699246527226268600466265901732651204742888 : Int) * 2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 - (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909 : Int) * 42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375) * (26981343423434278377287335401699387475928049131117496513627854283157495054933986186121299189000107415117729006427128819708625292900484189129382297600000000000 : Int) = (1465632679294369538913955324572588910030813033819446971375159499747044260557446383224967787047568082147750174695844399845912216353788705736361884653412359417 : Int) * 42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 * 2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) = N3.frac (1465632679294369538913955324572588910030813033819446971375159499747044260557446383224967787047568082147750174695844399845912216353788705736361884653412359417) (26981343423434278377287335401699387475928049131117496513627854283157495054933986186121299189000107415117729006427128819708625292900484189129382297600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G034082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26981343423434278377287335401699387475928049131117496513627854283157495054933986186121299189000107415117729006427128819708625292900484189129382297600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1465632679294369538913955324572588910030813033819446971375159499747044260557446383224967787047568082147750174695844399845912216353788705736361884653412359417 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 26981343423434278377287335401699387475928049131117496513627854283157495054933986186121299189000107415117729006427128819708625292900484189129382297600000000000) * (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 : Int) = (185499693921210611055231725615731299856377238796165414661218508340592926455813859257730327497051950355412007550319022742511124173203775145446916448488394124600726333 : Int) * 26981343423434278377287335401699387475928049131117496513627854283157495054933986186121299189000107415117729006427128819708625292900484189129382297600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) + ((q11EdgeS003G034082F03LogK : Rat) * L2.lo)) = N3.frac (185499693921210611055231725615731299856377238796165414661218508340592926455813859257730327497051950355412007550319022742511124173203775145446916448488394124600726333) (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2296489731981405780424893134731594958800566816222050583400231974424130605211922374535011278699246527226268600466265901732651204742888 : Int) * 2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 + (21416261399386273547438698461092292129090103510103648906191103748442377411735811003081455626772565633253510264663800640637905642455521909 : Int) * 42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375) * (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 : Int) = (293126535858873907877022615071817385614892879992695479643028355393864907298730133138140018021151184843108439696968168755497888435278463966079161757486768283 : Int) * 42276880832660408712702608218613633474912401010918639033679465859193812973300683443143803129209924024437896237852039907141373974609375 * 2452849402130388943389757763790853406902549921010681501238895843923408641357635107829209017181827946828884455129738983609875026627316744466307481600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) = N3.frac (293126535858873907877022615071817385614892879992695479643028355393864907298730133138140018021151184843108439696968168755497888435278463966079161757486768283) (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160889280714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((293126535858873907877022615071817385614892879992695479643028355393864907298730133138140018021151184843108439696968168755497888435278463966079161757486768283 : Int) * 1160889280714 + (1 : Int) * 5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000) * (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 : Int) = (293126535863522300083183657096650695363957747173098157372480717469166855418076973909874212109157618375652928298660468765088056721692776364657153437486768283 : Int) * 5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 * 1160889280714 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) + ((q11EdgeS003G034082F03LogUp - q11EdgeS003G034082F03LogDown) / q11EdgeS003G034082F03LogDown)) = N3.frac (293126535863522300083183657096650695363957747173098157372480717469166855418076973909874212109157618375652928298660468765088056721692776364657153437486768283) (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G034082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((293126535863522300083183657096650695363957747173098157372480717469166855418076973909874212109157618375652928298660468765088056721692776364657153437486768283 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000) * (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 : Int) = (185499693921256005511553736705629416963165153599006314569161641803980382508745651753316637553249001020765759430675386963321899001888952528621656700438636122537536707 : Int) * 5396268684686855675457467080339877495185609826223499302725570856631499010986797237224259837800021483023545801285425763941725058580096837825876459520000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) + ((q11EdgeS003G034082F03LogUp - q11EdgeS003G034082F03LogDown) / q11EdgeS003G034082F03LogDown)) + ((q11EdgeS003G034082F03LogK : Rat) * L2.hi)) = N3.frac (185499693921256005511553736705629416963165153599006314569161641803980382508745651753316637553249001020765759430675386963321899001888952528621656700438636122537536707) (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3870342644314 : Int) * 52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 ≤ (185499693921210611055231725615731299856377238796165414661218508340592926455813859257730327497051950355412007550319022742511124173203775145446916448488394124600726333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28062250071106733574975321277341875641606322387515412524487894889009547926356547697389521325554046620017686571832011439127105091361557780067891383979176468737425408 rfl
  have hInt114 : (185499693921210611055231725615731299856377238796165414661218508340592926455813859257730327497051950355412007550319022742511124173203775145446916448488394124600726333 : Int) * 1099511627776 < ((3870342644314 : Int)+1) * 52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24635686302788341380664005679102240522315648571698447853691508007782434602811394072378641152961788175134127893845974536866303683834700401825433416020823531262574591 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) + ((q11EdgeS003G034082F03LogK : Rat) * L2.lo))) = N3.frac (3870342644314) 1099511627776 := root129_rdn_cert (3870342644314 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3870342644316 : Int)-1) * 52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 < (185499693921256005511553736705629416963165153599006314569161641803980382508745651753316637553249001020765759430675386963321899001888952528621656700438636122537536707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25276046259832606091138604402749583154088318359544778517466795730916749320753671318278572120485788664312695490934951830580618733924028665973504292599984374920773631 rfl
  have hInt118 : (185499693921256005511553736705629416963165153599006314569161641803980382508745651753316637553249001020765759430675386963321899001888952528621656700438636122537536707 : Int) * 1099511627776 ≤ (3870342644316 : Int) * 52697936373895074955639326956444116163921970959213860378179402896791982529167941769768162478515834795151814465677985975993408775196258181893324800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27421890114062468864500722553694533009833652599669081860712607165875233208414270451489590358030046130839118974743034145412790041272229515919820507400015625079226368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) + ((q11EdgeS003G034082F03LogUp - q11EdgeS003G034082F03LogDown) / q11EdgeS003G034082F03LogDown)) + ((q11EdgeS003G034082F03LogK : Rat) * L2.hi))) = N3.frac (3870342644316) 1099511627776 := root129_rup_cert (3870342644316 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G034082F03LogPositive.lo = N3.frac (1935171322157) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G034082F03LogPositive.hi = N3.frac (967585661079) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3870342644314 : Int) * 549755813888 = (1935171322157 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) + ((q11EdgeS003G034082F03LogK : Rat) * L2.lo))) = q11EdgeS003G034082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3870342644316 : Int) * 274877906944 = (967585661079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082F03LogY * q11EdgeS003G034082F03LogP6) / ((1 : Rat) - (q11EdgeS003G034082F03LogY ^ 2))))) + ((q11EdgeS003G034082F03LogUp - q11EdgeS003G034082F03LogDown) / q11EdgeS003G034082F03LogDown)) + ((q11EdgeS003G034082F03LogK : Rat) * L2.hi))) = q11EdgeS003G034082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G034082F03LogValue : QI := ⟨((1935171322157 : Rat) / 549755813888), ((967585661079 : Rat) / 274877906944)⟩
theorem q11EdgeS003G034082F03LogValue_exact : logI q11EdgeS003G034082F03LogArgument = q11EdgeS003G034082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082F03LogArgument q11EdgeS003G034082F03LogK q11EdgeS003G034082F03LogPositive q11EdgeS003G034082F03LogValue q11EdgeS003G034082F03LogK_exact q11EdgeS003G034082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F03LogArgument = N3.frac (57780161230365368848121929656058753373373241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (57780161230365368848121929656058753373373241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57780161230365368848121929656058753373373240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F03LogPositive.lo = N3.frac (1935171322157) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G034082F03LogPositive.hi = N3.frac (967585661079) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G034082F03LogValue.lo = N3.frac (1935171322157) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G034082F03LogValue.hi = N3.frac (967585661079) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1935171322157 : Int) * 549755813888 = (1935171322157 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G034082F03LogPositive.lo = q11EdgeS003G034082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (967585661079 : Int) * 274877906944 = (967585661079 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G034082F03LogPositive.hi = q11EdgeS003G034082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082F03AtanMagnitude : Rat := ((7576392139188714767829 : Rat) / 615177522025000000000)
def q11EdgeS003G034082F03AtanReduced : Rat := ((615177522025000000000 : Rat) / 7576392139188714767829)
def q11EdgeS003G034082F03AtanRatio : Rat := ((615177522025000000000 : Rat) / 7576392139188714767829)
def q11EdgeS003G034082F03AtanDown : Rat := ((89276640673 : Rat) / 1099511627776)
def q11EdgeS003G034082F03AtanUp : Rat := ((44638320337 : Rat) / 549755813888)
def q11EdgeS003G034082F03AtanIndex : Nat := 0
theorem q11EdgeS003G034082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082F03AtanArgument = q11EdgeS003G034082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082F03AtanArgument = N3.frac (7576392139188714767829) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (7576392139188714767829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7576392139188714767829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082F03AtanMagnitude = N3.frac (7576392139188714767829) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7576392139188714767829 : Int) * 615177522025000000000 = (7576392139188714767829 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082F03AtanArgument = q11EdgeS003G034082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082F03AtanMagnitude = q11EdgeS003G034082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G034082F03AtanMagnitude = N3.frac (7576392139188714767829) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (7576392139188714767829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6961214617163714767828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (7576392139188714767829 : Int) = (615177522025000000000 : Int) * 1 * (7576392139188714767829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082F03AtanMagnitude) = N3.frac (615177522025000000000) (7576392139188714767829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082F03AtanReduced = N3.frac (615177522025000000000) (7576392139188714767829) := rfl
  have hInt14 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 7576392139188714767829 = (615177522025000000000 : Int) * 7576392139188714767829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082F03AtanMagnitude) = q11EdgeS003G034082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082F03AtanIndex_exact : atIdx q11EdgeS003G034082F03AtanReduced = q11EdgeS003G034082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G034082F03AtanReduced = N3.frac (615177522025000000000) (7576392139188714767829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7576392139188714767829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7576392139188714767828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (615177522025000000000 : Int) * 8 < (1 : Int) * 7576392139188714767829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2654971962988714767828 rfl
  have hBridge13 : q11EdgeS003G034082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G034082F03AtanIndex]
theorem q11EdgeS003G034082F03AtanRatio_exact : (q11EdgeS003G034082F03AtanReduced - (q11EdgeS003G034082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082F03AtanReduced * ((q11EdgeS003G034082F03AtanIndex : Rat) / 4)) = q11EdgeS003G034082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G034082F03AtanReduced = N3.frac (615177522025000000000) (7576392139188714767829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G034082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G034082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G034082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 1 - (0 : Int) * 7576392139188714767829) * (7576392139188714767829 : Int) = (615177522025000000000 : Int) * 7576392139188714767829 * 1 := rfl
  have hBridge16 : (q11EdgeS003G034082F03AtanReduced - ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (615177522025000000000) (7576392139188714767829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7576392139188714767829 * 1 := rfl
  have hBridge22 : (q11EdgeS003G034082F03AtanReduced * ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082F03AtanReduced * ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (615177522025000000000 : Int) * 1 * (7576392139188714767829 : Int) = (615177522025000000000 : Int) * 7576392139188714767829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F03AtanReduced - ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F03AtanReduced * ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (615177522025000000000) (7576392139188714767829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082F03AtanRatio = N3.frac (615177522025000000000) (7576392139188714767829) := rfl
  have hInt35 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7576392139188714767829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (615177522025000000000 : Int) * 7576392139188714767829 = (615177522025000000000 : Int) * 7576392139188714767829 := rfl
  have hBridge38 : ((q11EdgeS003G034082F03AtanReduced - ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F03AtanReduced * ((q11EdgeS003G034082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082F03AtanDown_exact : rdn q11EdgeS003G034082F03AtanRatio = q11EdgeS003G034082F03AtanDown := by
  have hBridge1 : q11EdgeS003G034082F03AtanRatio = N3.frac (615177522025000000000) (7576392139188714767829) := rfl
  have hInt2 : 0 < (7576392139188714767829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89276640673 : Int) * 7576392139188714767829 ≤ (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4821151702241746691083 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 < ((89276640673 : Int)+1) * 7576392139188714767829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2755240436946968076745 rfl
  have hBridge5 : (rdn q11EdgeS003G034082F03AtanRatio) = N3.frac (89276640673) 1099511627776 := root129_rdn_cert (89276640673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89276640673 : Int) * 1099511627776 = (89276640673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082F03AtanRatio) = q11EdgeS003G034082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082F03AtanUp_exact : rup q11EdgeS003G034082F03AtanRatio = q11EdgeS003G034082F03AtanUp := by
  have hBridge1 : q11EdgeS003G034082F03AtanRatio = N3.frac (615177522025000000000) (7576392139188714767829) := rfl
  have hInt2 : 0 < (7576392139188714767829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89276640674 : Int)-1) * 7576392139188714767829 < (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4821151702241746691082 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 ≤ (89276640674 : Int) * 7576392139188714767829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2755240436946968076746 rfl
  have hBridge5 : (rup q11EdgeS003G034082F03AtanRatio) = N3.frac (89276640674) 1099511627776 := root129_rup_cert (89276640674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F03AtanUp = N3.frac (44638320337) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89276640674 : Int) * 549755813888 = (44638320337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082F03AtanRatio) = q11EdgeS003G034082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082F03AtanH0 : Rat := ((811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G034082F03AtanH1 : Rat := ((223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G034082F03AtanH2 : Rat := ((110789850004844157428059824989134170649468961116015628371398755197749265583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G034082F03AtanH3 : Rat := ((13086429899212430611076942712792228137169707729309 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G034082F03AtanH4 : Rat := ((1202404649875656118248325 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G034082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F03AtanP1 : Rat := ((7970318569855957892929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G034082F03AtanP2 : Rat := ((63525978104990721938320908911669453428199041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G034082F03AtanP3 : Rat := ((506322282958470545002716459669056325341112248646426675725578481089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G034082F03AtanP4 : Rat := ((4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G034082F03AtanP5 : Rat := ((32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G034082F03AtanP6 : Rat := ((256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G034082F03AtanH6_exact : hsum (-q11EdgeS003G034082F03AtanDown ^ 2) 6 0 = q11EdgeS003G034082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge8 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (-7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082F03AtanH5_exact : hsum (-q11EdgeS003G034082F03AtanDown ^ 2) 5 1 = q11EdgeS003G034082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge8 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (-7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7970318569855957892929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH6)) = q11EdgeS003G034082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F03AtanDown ^ 2) 5 0 q11EdgeS003G034082F03AtanH6 q11EdgeS003G034082F03AtanH5 q11EdgeS003G034082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_05856468be926ed4 : q11EdgeS003G034082F03AtanH4 = N3.frac (1202404649875656118248325) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanH4_exact : hsum (-q11EdgeS003G034082F03AtanDown ^ 2) 4 2 = q11EdgeS003G034082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge8 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (-7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F03AtanH4 = N3.frac (1202404649875656118248325) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05856468be926ed4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7970318569855957892929 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-724574415441450717539 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH5) = N3.frac (-724574415441450717539) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-724574415441450717539 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202404649875656118248325 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH5)) = N3.frac (1202404649875656118248325) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202404649875656118248325 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202404649875656118248325 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH5)) = q11EdgeS003G034082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F03AtanDown ^ 2) 4 1 q11EdgeS003G034082F03AtanH5 q11EdgeS003G034082F03AtanH4 q11EdgeS003G034082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a09528c52a1b89b2 : q11EdgeS003G034082F03AtanH3 = N3.frac (13086429899212430611076942712792228137169707729309) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanH3_exact : hsum (-q11EdgeS003G034082F03AtanDown ^ 2) 3 3 = q11EdgeS003G034082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge8 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (-7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F03AtanH3 = N3.frac (13086429899212430611076942712792228137169707729309) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a09528c52a1b89b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F03AtanH4 = N3.frac (1202404649875656118248325) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05856468be926ed4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-7970318569855957892929 : Int) * (1202404649875656118248325 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-9583548109385093250888683093474148533383593925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH4) = N3.frac (-9583548109385093250888683093474148533383593925) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-9583548109385093250888683093474148533383593925 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13086429899212430611076942712792228137169707729309 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH4)) = N3.frac (13086429899212430611076942712792228137169707729309) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13086429899212430611076942712792228137169707729309 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13086429899212430611076942712792228137169707729309 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH4)) = q11EdgeS003G034082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F03AtanDown ^ 2) 3 2 q11EdgeS003G034082F03AtanH4 q11EdgeS003G034082F03AtanH3 q11EdgeS003G034082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b492b918345dd995 : q11EdgeS003G034082F03AtanH2 = N3.frac (110789850004844157428059824989134170649468961116015628371398755197749265583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanH2_exact : hsum (-q11EdgeS003G034082F03AtanDown ^ 2) 2 4 = q11EdgeS003G034082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge8 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (-7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F03AtanH2 = N3.frac (110789850004844157428059824989134170649468961116015628371398755197749265583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b492b918345dd995
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F03AtanH3 = N3.frac (13086429899212430611076942712792228137169707729309) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a09528c52a1b89b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-7970318569855957892929 : Int) * (13086429899212430611076942712792228137169707729309 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-104303015238811067137583511533939169532504877429673198052487096737156061 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH3) = N3.frac (-104303015238811067137583511533939169532504877429673198052487096737156061) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-104303015238811067137583511533939169532504877429673198052487096737156061 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110789850004844157428059824989134170649468961116015628371398755197749265583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH3)) = N3.frac (110789850004844157428059824989134170649468961116015628371398755197749265583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110789850004844157428059824989134170649468961116015628371398755197749265583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110789850004844157428059824989134170649468961116015628371398755197749265583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH3)) = q11EdgeS003G034082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F03AtanDown ^ 2) 2 3 q11EdgeS003G034082F03AtanH3 q11EdgeS003G034082F03AtanH2 q11EdgeS003G034082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50cdb13b49415c1b : q11EdgeS003G034082F03AtanH1 = N3.frac (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanH1_exact : hsum (-q11EdgeS003G034082F03AtanDown ^ 2) 1 5 = q11EdgeS003G034082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge8 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (-7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F03AtanH1 = N3.frac (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50cdb13b49415c1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F03AtanH2 = N3.frac (110789850004844157428059824989134170649468961116015628371398755197749265583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b492b918345dd995
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7970318569855957892929 : Int) * (110789850004844157428059824989134170649468961116015628371398755197749265583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-883030398845165574468090870188924755258133035801311693512414096632722628829816458818681898762607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH2) = N3.frac (-883030398845165574468090870188924755258133035801311693512414096632722628829816458818681898762607) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-883030398845165574468090870188924755258133035801311693512414096632722628829816458818681898762607 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH2)) = N3.frac (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH2)) = q11EdgeS003G034082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F03AtanDown ^ 2) 1 4 q11EdgeS003G034082F03AtanH2 q11EdgeS003G034082F03AtanH1 q11EdgeS003G034082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_60a973bd9f67b4ed : q11EdgeS003G034082F03AtanH0 = N3.frac (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanH0_exact : hsum (-q11EdgeS003G034082F03AtanDown ^ 2) 0 6 = q11EdgeS003G034082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge8 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (-7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F03AtanH0 = N3.frac (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60a973bd9f67b4ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F03AtanH1 = N3.frac (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50cdb13b49415c1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-7970318569855957892929 : Int) * (223395608372850393077009188277614047278025841811647229150926954724700348578137441293592337229577873 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1780534165838398597633052472980630561666572439260819298378940241159590133126446687416320731502041270247553614509201560017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH1) = N3.frac (-1780534165838398597633052472980630561666572439260819298378940241159590133126446687416320731502041270247553614509201560017) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1780534165838398597633052472980630561666572439260819298378940241159590133126446687416320731502041270247553614509201560017 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH1)) = N3.frac (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F03AtanDown ^ 2)) * q11EdgeS003G034082F03AtanH1)) = q11EdgeS003G034082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F03AtanDown ^ 2) 0 5 q11EdgeS003G034082F03AtanH1 q11EdgeS003G034082F03AtanH0 q11EdgeS003G034082F03AtanH1_exact hBridge33
theorem q11EdgeS003G034082F03AtanP0_exact : (q11EdgeS003G034082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09d80353dfceb730 : q11EdgeS003G034082F03AtanP1 = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanP1_exact : (q11EdgeS003G034082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G034082F03AtanP1 = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09d80353dfceb730
  have hBridge2 : q11EdgeS003G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge10 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7970318569855957892929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03AtanP0 * (q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7970318569855957892929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7970318569855957892929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F03AtanP0 * (q11EdgeS003G034082F03AtanDown ^ 2)) = q11EdgeS003G034082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03AtanDown ^ 2) 0 q11EdgeS003G034082F03AtanP0 q11EdgeS003G034082F03AtanP1 q11EdgeS003G034082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_247b2fb42474b360 : q11EdgeS003G034082F03AtanP2 = N3.frac (63525978104990721938320908911669453428199041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanP2_exact : (q11EdgeS003G034082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G034082F03AtanP2 = N3.frac (63525978104990721938320908911669453428199041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_247b2fb42474b360
  have hBridge2 : q11EdgeS003G034082F03AtanP1 = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09d80353dfceb730
  have hBridge3 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge10 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7970318569855957892929 : Int) * (7970318569855957892929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63525978104990721938320908911669453428199041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03AtanP1 * (q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (63525978104990721938320908911669453428199041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63525978104990721938320908911669453428199041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63525978104990721938320908911669453428199041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F03AtanP1 * (q11EdgeS003G034082F03AtanDown ^ 2)) = q11EdgeS003G034082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03AtanDown ^ 2) 1 q11EdgeS003G034082F03AtanP1 q11EdgeS003G034082F03AtanP2 q11EdgeS003G034082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e074c1529c8c9912 : q11EdgeS003G034082F03AtanP3 = N3.frac (506322282958470545002716459669056325341112248646426675725578481089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanP3_exact : (q11EdgeS003G034082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G034082F03AtanP3 = N3.frac (506322282958470545002716459669056325341112248646426675725578481089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e074c1529c8c9912
  have hBridge2 : q11EdgeS003G034082F03AtanP2 = N3.frac (63525978104990721938320908911669453428199041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_247b2fb42474b360
  have hBridge3 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge10 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63525978104990721938320908911669453428199041 : Int) * (7970318569855957892929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (506322282958470545002716459669056325341112248646426675725578481089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03AtanP2 * (q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (506322282958470545002716459669056325341112248646426675725578481089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506322282958470545002716459669056325341112248646426675725578481089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (506322282958470545002716459669056325341112248646426675725578481089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F03AtanP2 * (q11EdgeS003G034082F03AtanDown ^ 2)) = q11EdgeS003G034082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03AtanDown ^ 2) 2 q11EdgeS003G034082F03AtanP2 q11EdgeS003G034082F03AtanP3 q11EdgeS003G034082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f7c9038fa437d37 : q11EdgeS003G034082F03AtanP4 = N3.frac (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanP4_exact : (q11EdgeS003G034082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G034082F03AtanP4 = N3.frac (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f7c9038fa437d37
  have hBridge2 : q11EdgeS003G034082F03AtanP3 = N3.frac (506322282958470545002716459669056325341112248646426675725578481089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e074c1529c8c9912
  have hBridge3 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge10 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506322282958470545002716459669056325341112248646426675725578481089 : Int) * (7970318569855957892929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03AtanP3 * (q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F03AtanP3 * (q11EdgeS003G034082F03AtanDown ^ 2)) = q11EdgeS003G034082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03AtanDown ^ 2) 3 q11EdgeS003G034082F03AtanP3 q11EdgeS003G034082F03AtanP4 q11EdgeS003G034082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3960352894a56936 : q11EdgeS003G034082F03AtanP5 = N3.frac (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanP5_exact : (q11EdgeS003G034082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G034082F03AtanP5 = N3.frac (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3960352894a56936
  have hBridge2 : q11EdgeS003G034082F03AtanP4 = N3.frac (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f7c9038fa437d37
  have hBridge3 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge10 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4035549894195760595138834526055254675972724275400757596561188225769636150543564713319681 : Int) * (7970318569855957892929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03AtanP4 * (q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F03AtanP4 * (q11EdgeS003G034082F03AtanDown ^ 2)) = q11EdgeS003G034082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03AtanDown ^ 2) 4 q11EdgeS003G034082F03AtanP4 q11EdgeS003G034082F03AtanP5 q11EdgeS003G034082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_abf46713254a3d21 : q11EdgeS003G034082F03AtanP6 = N3.frac (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanP6_exact : (q11EdgeS003G034082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G034082F03AtanP6 = N3.frac (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_abf46713254a3d21
  have hBridge2 : q11EdgeS003G034082F03AtanP5 = N3.frac (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3960352894a56936
  have hBridge3 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89276640673 : Int) * (89276640673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7970318569855957892929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F03AtanDown ^ 2) = (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanDown) := pow_two q11EdgeS003G034082F03AtanDown
  have hBridge10 : (q11EdgeS003G034082F03AtanDown ^ 2) = N3.frac (7970318569855957892929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32164618261288716776759196082096074505072534572417815902787369839958700257001394976791271397490159089546435649 : Int) * (7970318569855957892929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F03AtanP5 * (q11EdgeS003G034082F03AtanDown ^ 2)) = N3.frac (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F03AtanP5 * (q11EdgeS003G034082F03AtanDown ^ 2)) = q11EdgeS003G034082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F03AtanDown ^ 2) 5 q11EdgeS003G034082F03AtanP5 q11EdgeS003G034082F03AtanP6 q11EdgeS003G034082F03AtanP5_exact hBridge19
def q11EdgeS003G034082F03AtanSeries : QI := ⟨((1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Rat) / (4095 * 2 ^ 520)), ((1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G034082F03AtanShifted : QI := ⟨((1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Rat) / (4095 * 2 ^ 520)), ((1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G034082F03AtanPositive : QI := ⟨((399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937 : Rat) / (78105926513671875 * 2 ^ 520)), ((399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS003G034082F03AtanValue : QI := ⟨((819013805075 : Rat) / 549755813888), ((204753451269 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f227aef3ce526d5a : q11EdgeS003G034082F03AtanSeries.lo = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_477306f283bc28ee : q11EdgeS003G034082F03AtanSeries.hi = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanSeries_exact : atser q11EdgeS003G034082F03AtanRatio = q11EdgeS003G034082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082F03AtanRatio q11EdgeS003G034082F03AtanDown q11EdgeS003G034082F03AtanUp q11EdgeS003G034082F03AtanH0 q11EdgeS003G034082F03AtanP6 q11EdgeS003G034082F03AtanSeries
    q11EdgeS003G034082F03AtanDown_exact q11EdgeS003G034082F03AtanUp_exact q11EdgeS003G034082F03AtanH0_exact q11EdgeS003G034082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F03AtanDown = N3.frac (89276640673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082F03AtanUp = N3.frac (44638320337) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082F03AtanH0 = N3.frac (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60a973bd9f67b4ed
  have hBridge7 : q11EdgeS003G034082F03AtanP6 = N3.frac (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_abf46713254a3d21
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89276640673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89276640673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (89276640673 : Int) * (811628177431537807143981486707968109852190752301944587243278757069144410802178529620921965551741375632061945556906258853423 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (72459437156637288866207607563391594629217024935114254514475497229236064178732392274562537221535698981730312571561208945201770147073679 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanH0) = N3.frac (72459437156637288866207607563391594629217024935114254514475497229236064178732392274562537221535698981730312571561208945201770147073679) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89276640673 : Int) * (256362254220277512069783973754999445025442015029540276531325932355263491837608183662787199280682336509010751634289430369420330625921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22887160852143993235396524325659147990850804118789332748268240091127563341021414280626841791845521026773022100348104980772592504591206296684833 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanP6) = N3.frac (22887160852143993235396524325659147990850804118789332748268240091127563341021414280626841791845521026773022100348104980772592504591206296684833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22887160852143993235396524325659147990850804118789332748268240091127563341021414280626841791845521026773022100348104980772592504591206296684833 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22887160852143993235396524325659147990850804118789332748268240091127563341021414280626841791845521026773022100348104980772592504591206296684833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanP6) / (13 : Rat)) = N3.frac (22887160852143993235396524325659147990850804118789332748268240091127563341021414280626841791845521026773022100348104980772592504591206296684833) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((72459437156637288866207607563391594629217024935114254514475497229236064178732392274562537221535698981730312571561208945201770147073679 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22887160852143993235396524325659147990850804118789332748268240091127563341021414280626841791845521026773022100348104980772592504591206296684833 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanH0) - ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanP6) / (13 : Rat))) = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((72459437156637288866207607563391594629217024935114254514475497229236064178732392274562537221535698981730312571561208945201770147073679 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22887160852143993235396524325659147990850804118789332748268240091127563341021414280626841791845521026773022100348104980772592504591206296684833 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1138775097894239056696777412097225205188736269225554151379977326032221585822932455054062379397023209774176432955145211046825169306531901246041527221767084161947 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanH0) + ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanP6) / (13 : Rat))) = N3.frac (1138775097894239056696777412097225205188736269225554151379977326032221585822932455054062379397023209774176432955145211046825169306531901246041527221767084161947) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44638320337 : Int) * 1099511627776 - (89276640673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G034082F03AtanUp - q11EdgeS003G034082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1138775097894239056696777412097225205188736269225554151379977326032221585822932455054062379397023209774176432955145211046825169306531901246041527221767084161947 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanH0) + ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F03AtanUp - q11EdgeS003G034082F03AtanDown)) = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082F03AtanSeries.lo = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f227aef3ce526d5a
  have hBridge52 : q11EdgeS003G034082F03AtanSeries.hi = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477306f283bc28ee
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanH0) - ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanP6) / (13 : Rat))) = q11EdgeS003G034082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanH0) + ((q11EdgeS003G034082F03AtanDown * q11EdgeS003G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F03AtanUp - q11EdgeS003G034082F03AtanDown)) = q11EdgeS003G034082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_934496a5a109616b : q11EdgeS003G034082F03AtanShifted.lo = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_053a0f29b289b185 : q11EdgeS003G034082F03AtanShifted.hi = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanShifted_exact : atanS q11EdgeS003G034082F03AtanReduced = q11EdgeS003G034082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082F03AtanReduced q11EdgeS003G034082F03AtanRatio q11EdgeS003G034082F03AtanIndex q11EdgeS003G034082F03AtanSeries q11EdgeS003G034082F03AtanShifted
    q11EdgeS003G034082F03AtanIndex_exact q11EdgeS003G034082F03AtanRatio_exact q11EdgeS003G034082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F03AtanSeries.lo = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f227aef3ce526d5a
  have hBridge5 : q11EdgeS003G034082F03AtanSeries.hi = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477306f283bc28ee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G034082F03AtanSeries.lo) = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G034082F03AtanSeries.hi) = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G034082F03AtanShifted.lo = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934496a5a109616b
  have hBridge17 : q11EdgeS003G034082F03AtanShifted.hi = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_053a0f29b289b185
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G034082F03AtanSeries.lo) = q11EdgeS003G034082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G034082F03AtanSeries.hi) = q11EdgeS003G034082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G034082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0111d3645aef596c : q11EdgeS003G034082F03AtanPositive.lo = N3.frac (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_486effd49bd6650a : q11EdgeS003G034082F03AtanPositive.hi = N3.frac (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F03AtanPositive_exact : atanP q11EdgeS003G034082F03AtanMagnitude = q11EdgeS003G034082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082F03AtanMagnitude q11EdgeS003G034082F03AtanReduced q11EdgeS003G034082F03AtanShifted q11EdgeS003G034082F03AtanPositive
    q11EdgeS003G034082F03AtanReduced_exact q11EdgeS003G034082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F03AtanMagnitude = N3.frac (7576392139188714767829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (7576392139188714767829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6961214617163714767828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082F03AtanShifted.lo = N3.frac (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934496a5a109616b
  have hBridge24 : q11EdgeS003G034082F03AtanShifted.hi = N3.frac (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_053a0f29b289b185
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1138775097907022617010321400284732845844739285247594660774190382894989833572598352324529319611415863266221432577044702329767329427288760706448212750096342432667 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F03AtanShifted.hi) = N3.frac (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1138775097894224637785440561381486905378411103962319915373382488752590176831675044689157535906026414863847570276898344042901950000394014512763634761800172717157 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F03AtanShifted.lo) = N3.frac (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082F03AtanPositive.lo = N3.frac (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0111d3645aef596c
  have hBridge46 : q11EdgeS003G034082F03AtanPositive.hi = N3.frac (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_486effd49bd6650a
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F03AtanShifted.hi) = q11EdgeS003G034082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F03AtanShifted.lo) = q11EdgeS003G034082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082F03AtanValue_exact : atanI q11EdgeS003G034082F03AtanArgument = q11EdgeS003G034082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082F03AtanArgument q11EdgeS003G034082F03AtanMagnitude q11EdgeS003G034082F03AtanPositive q11EdgeS003G034082F03AtanValue
    q11EdgeS003G034082F03AtanMagnitude_exact q11EdgeS003G034082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F03AtanArgument = N3.frac (7576392139188714767829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (7576392139188714767829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7576392139188714767829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F03AtanPositive.lo = N3.frac (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0111d3645aef596c
  have hBridge10 : q11EdgeS003G034082F03AtanPositive.hi = N3.frac (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_486effd49bd6650a
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1638027610150 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25568814267138303281041055251042804357553819840056372401826898990019439593398602484932912233936403479967924130832024301571646939028206779529766547014872523646613522703450112 rfl
  have hInt13 : (399395461074906594538809724489027923617692838643319037966505047534397773536968569886099023622041175666803014298573851737309480969860534752871881151739331453397319849067249937 : Int) * 1099511627776 < ((1638027610150 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 242521876519555715873039180919137566208989163730870633856854664057053918332144243560006908327555146990689695299215145514083246372079806911537839862555021876353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS003G034082F03AtanPositive.lo) = N3.frac (1638027610150) 1099511627776 := root129_rdn_cert (1638027610150 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1638027610152 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25871202228461453895512259498005629296703521902792910264070474282161571796845817281221442948314082481710305243261986768169906566063222021354981827776442896898041201645584383 rfl
  have hInt17 : (399395461075150696621923570408614735778632158076834024166124412044507040692989671404706807550825030194009026387758002419633803678272038191398790299773298831184742536876818159 : Int) * 1099511627776 ≤ (1638027610152 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 242219488558232565258567976672174741269839461668134095994611088764911786128697028763718377613177467988947314186785183047484986745044791669712624581793451503101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS003G034082F03AtanPositive.hi) = N3.frac (1638027610152) 1099511627776 := root129_rup_cert (1638027610152 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082F03AtanValue.lo = N3.frac (819013805075) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G034082F03AtanValue.hi = N3.frac (204753451269) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638027610150 : Int) * 549755813888 = (819013805075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082F03AtanPositive.lo) = q11EdgeS003G034082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638027610152 : Int) * 137438953472 = (204753451269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082F03AtanPositive.hi) = q11EdgeS003G034082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082F03 : EV := ⟨⟨((1402994041771 : Rat) / 274877906944), ((1402994041773 : Rat) / 274877906944)⟩, ⟨((1935171322157 : Rat) / 1099511627776), ((967585661079 : Rat) / 549755813888)⟩, ⟨((819013805075 : Rat) / 549755813888), ((204753451269 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G034082F03AtU_exact : edge q11EdgeS003G034082F03U q11EdgeS003G034082Y = q11EdgeS003G034082F03 := by
  refine q11Edge082_exact q11EdgeS003G034082F03U q11EdgeS003G034082Y q11EdgeS003G034082F03LogArgument q11EdgeS003G034082F03AtanArgument q11EdgeS003G034082F03LogValue q11EdgeS003G034082F03AtanValue q11EdgeS003G034082F03
    q11EdgeS003G034082F03LogArgument_exact q11EdgeS003G034082F03AtanArgument_exact q11EdgeS003G034082F03LogValue_exact q11EdgeS003G034082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F03U = N3.frac (7576392139188714767829) (1307732443485794605000) := rfl
  have hBridge5 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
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
  have hInt17 : 0 < (1307732443485794605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307732443485794604999 rfl
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (7576392139188714767829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7576392139188714767829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082F03LogValue.lo = N3.frac (1935171322157) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G034082F03LogValue.hi = N3.frac (967585661079) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1935171322157 : Int) * (1099511627776 : Int) = (1935171322157 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.lo) = N3.frac (1935171322157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (967585661079 : Int) * (549755813888 : Int) = (967585661079 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.hi) = N3.frac (967585661079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082F03AtanValue.lo = N3.frac (819013805075) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G034082F03AtanValue.hi = N3.frac (204753451269) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1935171322157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (835659694381 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.lo) - (1 : Rat)) = N3.frac (835659694381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7576392139188714767829 : Int) * (835659694381 : Int) * (1437867027632551953676348948480000 : Int) = (6331285539545052196168163510868849 : Int) * 1307732443485794605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.lo) - (1 : Rat))) = N3.frac (6331285539545052196168163510868849) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (819013805075 : Int) * (2246667230675862427619295232 : Int) = (1574496509719702716490234375 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.lo) = N3.frac (1574496509719702716490234375) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6331285539545052196168163510868849 : Int) * 2246667230675862427619295232 + (1574496509719702716490234375 : Int) * 1437867027632551953676348948480000) * (1437867027632551953676348948480000 : Int) = (7338963305765661934721913510868849 : Int) * 1437867027632551953676348948480000 * 2246667230675862427619295232 := rfl
  have hBridge57 : ((q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.lo)) = N3.frac (7338963305765661934721913510868849) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((967585661079 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (417829847191 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.hi) - (1 : Rat)) = N3.frac (417829847191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7576392139188714767829 : Int) * (417829847191 : Int) * (718933513816275976838174474240000 : Int) = (3165642769776314294153676112818339 : Int) * 1307732443485794605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.hi) - (1 : Rat))) = N3.frac (3165642769776314294153676112818339) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (561666807668965606904823808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (204753451269 : Int) * (561666807668965606904823808 : Int) = (393624127430406286561640625 : Int) * 261546488697158921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.hi) = N3.frac (393624127430406286561640625) (561666807668965606904823808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (561666807668965606904823808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3165642769776314294153676112818339 : Int) * 561666807668965606904823808 + (393624127430406286561640625 : Int) * 718933513816275976838174474240000) * (718933513816275976838174474240000 : Int) = (3669481652887234340952576112818339 : Int) * 718933513816275976838174474240000 * 561666807668965606904823808 := rfl
  have hBridge77 : ((q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.hi)) = N3.frac (3669481652887234340952576112818339) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1437867027632551953676348948480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5611976167084 : Int) * 1437867027632551953676348948480000 ≤ (7338963305765661934721913510868849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944132110119883678811044209229824 rfl
  have hInt80 : (7338963305765661934721913510868849 : Int) * 1099511627776 < ((5611976167084 : Int)+1) * 1437867027632551953676348948480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493734917512668274865304739250175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.lo))) = N3.frac (5611976167084) 1099511627776 := root129_rdn_cert (5611976167084 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (718933513816275976838174474240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5611976167092 : Int)-1) * 718933513816275976838174474240000 < (3669481652887234340952576112818339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281091923773261110517217638744063 rfl
  have hInt84 : (3669481652887234340952576112818339 : Int) * 1099511627776 ≤ (5611976167092 : Int) * 718933513816275976838174474240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437841590043014866320956835495936 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.hi))) = N3.frac (5611976167092) 1099511627776 := root129_rup_cert (5611976167092 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082F03.g.lo = N3.frac (1402994041771) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5611976167084 : Int) * 274877906944 = (1402994041771 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.lo))) = q11EdgeS003G034082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082F03.g.hi = N3.frac (1402994041773) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5611976167092 : Int) * 274877906944 = (1402994041773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F03AtanValue.hi))) = q11EdgeS003G034082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082F03.l.lo = N3.frac (1935171322157) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1935171322157 : Int) * 1099511627776 = (1935171322157 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.lo) = q11EdgeS003G034082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082F03.l.hi = N3.frac (967585661079) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (967585661079 : Int) * 549755813888 = (967585661079 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F03LogValue.hi) = q11EdgeS003G034082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082F03.a.lo = N3.frac (819013805075) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819013805075 : Int) * 549755813888 = (819013805075 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G034082F03AtanValue.lo = q11EdgeS003G034082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082F03.a.hi = N3.frac (204753451269) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204753451269 : Int) * 137438953472 = (204753451269 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G034082F03AtanValue.hi = q11EdgeS003G034082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082F03_exact : edge (q11EdgeS003G034082X + frequencyEdge 3) q11EdgeS003G034082Y = q11EdgeS003G034082F03 := by
  rw [q11EdgeS003G034082F03U_exact]
  exact q11EdgeS003G034082F03AtU_exact

end Li2Lean.P0.Q11Data
end
