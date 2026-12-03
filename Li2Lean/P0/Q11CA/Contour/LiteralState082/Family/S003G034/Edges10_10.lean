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
def q11EdgeS003G034082F01U : Rat := ((4960927252217125557829 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082F01LogArgument : Rat := ((24989242585395379058026944619678554423193241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082F01AtanArgument : Rat := ((4960927252217125557829 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082F01U_exact : q11EdgeS003G034082X + frequencyEdge 1 = q11EdgeS003G034082F01U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 2 + (3 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (4960927252217125557829 : Int) * 1307732443485794605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G034082X + frequencyEdge 1) = N3.frac (4960927252217125557829) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082F01U = N3.frac (4960927252217125557829) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4960927252217125557829 : Int) * 1307732443485794605000 = (4960927252217125557829 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X + frequencyEdge 1) = q11EdgeS003G034082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082F01LogArgument_exact : q11EdgeS003G034082F01U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082F01LogArgument := by
  have hBridge1 : q11EdgeS003G034082F01U = N3.frac (4960927252217125557829) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4960927252217125557829 : Int) * (4960927252217125557829 : Int) * (1710164143745326980421736428247106025000000 : Int) = (24610799201790559697926319619678554423193241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082F01U * q11EdgeS003G034082F01U) = N3.frac (24610799201790559697926319619678554423193241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01U ^ 2) = (q11EdgeS003G034082F01U * q11EdgeS003G034082F01U) := pow_two q11EdgeS003G034082F01U
  have hBridge8 : (q11EdgeS003G034082F01U ^ 2) = N3.frac (24610799201790559697926319619678554423193241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((24610799201790559697926319619678554423193241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (24989242585395379058026944619678554423193241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082F01U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (24989242585395379058026944619678554423193241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082F01LogArgument = N3.frac (24989242585395379058026944619678554423193241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24989242585395379058026944619678554423193241 : Int) * 1710164143745326980421736428247106025000000 = (24989242585395379058026944619678554423193241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082F01U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082F01AtanArgument_exact : q11EdgeS003G034082F01U / q11EdgeS003G034082Y = q11EdgeS003G034082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G034082F01U = N3.frac (4960927252217125557829) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4960927252217125557829 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (4960927252217125557829 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082F01U / q11EdgeS003G034082Y) = N3.frac (4960927252217125557829) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082F01AtanArgument = N3.frac (4960927252217125557829) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4960927252217125557829 : Int) * 615177522025000000000 = (4960927252217125557829 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082F01U / q11EdgeS003G034082Y) = q11EdgeS003G034082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082F01LogK : Int := 4
def q11EdgeS003G034082F01LogDown : Rat := ((502071009025 : Rat) / 549755813888)
def q11EdgeS003G034082F01LogUp : Rat := ((1004142018051 : Rat) / 1099511627776)
def q11EdgeS003G034082F01LogY : Rat := ((-47684804863 : Rat) / 1051826822913)
theorem q11EdgeS003G034082F01LogK_exact : logRed q11EdgeS003G034082F01LogArgument = q11EdgeS003G034082F01LogK := by
  have hBridge1 : q11EdgeS003G034082F01LogArgument = N3.frac (24989242585395379058026944619678554423193241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-67843676748478274251672536107610741359639 : Int) * 24989242585395379058026944619678554423193241 + (991344662647388736599723575614286239874175 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082F01LogArgument.num = (24989242585395379058026944619678554423193241 : Int) ∧ q11EdgeS003G034082F01LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (-67843676748478274251672536107610741359639) (991344662647388736599723575614286239874175) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24989242585395379058026944619678554423193241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24989242585395379058026944619678554423193241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24989242585395379058026944619678554423193241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27362626299925231686747782851953696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24989242585395379058026944619678554423193241 : Int) * 1 * (27362626299925231686747782851953696400000000 : Int) = (24989242585395379058026944619678554423193241 : Int) * 1710164143745326980421736428247106025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082F01LogArgument / pow2z (4 : Int)) = N3.frac (24989242585395379058026944619678554423193241) (27362626299925231686747782851953696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27362626299925231686747782851953696400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27362626299925231686747782851953696399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24989242585395379058026944619678554423193241 : Int) * 3 ≤ (4 : Int) * 27362626299925231686747782851953696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34482777443514789572910297548779122330420277 rfl
  have hBridge42 : (q11EdgeS003G034082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27362626299925231686747782851953696400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27362626299925231686747782851953696399999999 rfl
  have hInt45 : (2 : Int) * 27362626299925231686747782851953696400000000 ≤ (24989242585395379058026944619678554423193241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20242475156335673800585268155128270469579723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G034082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24989242585395379058026944619678554423193241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G034082F01LogDown_exact : rdn (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK) = q11EdgeS003G034082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogArgument = N3.frac (24989242585395379058026944619678554423193241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27362626299925231686747782851953696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24989242585395379058026944619678554423193241 : Int) * 1 * (27362626299925231686747782851953696400000000 : Int) = (24989242585395379058026944619678554423193241 : Int) * 1710164143745326980421736428247106025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK) = N3.frac (24989242585395379058026944619678554423193241) (27362626299925231686747782851953696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27362626299925231686747782851953696400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1004142018050 : Int) * 27362626299925231686747782851953696400000000 ≤ (24989242585395379058026944619678554423193241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2485202595023323326603527470785159711062016 rfl
  have hInt18 : (24989242585395379058026944619678554423193241 : Int) * 1099511627776 < ((1004142018050 : Int)+1) * 27362626299925231686747782851953696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24877423704901908360144255381168536688937983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK)) = N3.frac (1004142018050) 1099511627776 := root129_rdn_cert (1004142018050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F01LogDown = N3.frac (502071009025) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1004142018050 : Int) * 549755813888 = (502071009025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK)) = q11EdgeS003G034082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F01LogUp_exact : rup (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK) = q11EdgeS003G034082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogArgument = N3.frac (24989242585395379058026944619678554423193241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27362626299925231686747782851953696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24989242585395379058026944619678554423193241 : Int) * 1 * (27362626299925231686747782851953696400000000 : Int) = (24989242585395379058026944619678554423193241 : Int) * 1710164143745326980421736428247106025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK) = N3.frac (24989242585395379058026944619678554423193241) (27362626299925231686747782851953696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27362626299925231686747782851953696400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1004142018051 : Int)-1) * 27362626299925231686747782851953696400000000 < (24989242585395379058026944619678554423193241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2485202595023323326603527470785159711062015 rfl
  have hInt18 : (24989242585395379058026944619678554423193241 : Int) * 1099511627776 ≤ (1004142018051 : Int) * 27362626299925231686747782851953696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24877423704901908360144255381168536688937984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK)) = N3.frac (1004142018051) 1099511627776 := root129_rup_cert (1004142018051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F01LogUp = N3.frac (1004142018051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1004142018051 : Int) * 1099511627776 = (1004142018051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082F01LogArgument / pow2z q11EdgeS003G034082F01LogK)) = q11EdgeS003G034082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F01LogY_exact : logCoordinate q11EdgeS003G034082F01LogDown = q11EdgeS003G034082F01LogY := by
  have hBridge1 : q11EdgeS003G034082F01LogDown = N3.frac (502071009025) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((502071009025 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-47684804863 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082F01LogDown - (1 : Rat)) = N3.frac (-47684804863) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((502071009025 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1051826822913 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082F01LogDown + (1 : Rat)) = N3.frac (1051826822913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-47684804863 : Int) * 549755813888 * (1051826822913 : Int) = (-47684804863 : Int) * 549755813888 * (1051826822913 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082F01LogDown - (1 : Rat)) / (q11EdgeS003G034082F01LogDown + (1 : Rat))) = N3.frac (-47684804863) (1051826822913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082F01LogDown = ((q11EdgeS003G034082F01LogDown - (1 : Rat)) / (q11EdgeS003G034082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082F01LogDown = N3.frac (-47684804863) (1051826822913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt23 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-47684804863 : Int) * 1051826822913 = (-47684804863 : Int) * 1051826822913 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082F01LogDown = q11EdgeS003G034082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082F01LogH0 : Rat := ((212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796 : Rat) / 212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955)
def q11EdgeS003G034082F01LogH1 : Rat := ((64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689 : Rat) / 192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195)
def q11EdgeS003G034082F01LogH2 : Rat := ((34807516869323236972734234824106092660314896926442858974988303878741003296 : Rat) / 173782053532060169158262077375235336126182662379585804256660130216312826155)
def q11EdgeS003G034082F01LogH3 : Rat := ((4495140299461586078649678789966415845456566559677 : Rat) / 31415678017717237677412259510238936275388024953199)
def q11EdgeS003G034082F01LogH4 : Rat := ((451488921663896725033340 : Rat) / 4056578773130603359953753)
def q11EdgeS003G034082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F01LogP1 : Rat := ((2273840614822388448769 : Rat) / 1106339665399255461805569)
def q11EdgeS003G034082F01LogP2 : Rat := ((5170351141615857507267143769000682137615361 : Rat) / 1223987455235736532886191928970348166573559413761)
def q11EdgeS003G034082F01LogP3 : Rat := ((11756554418699439441405324945223954746883920004527997717575940609 : Rat) / 1354145871678390928505938265261574047736488278282486786415533482205035009)
def q11EdgeS003G034082F01LogP4 : Rat := ((26732530927608401012163465624984734680241855289412146119357142884982944290391583160321 : Rat) / 1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121)
def q11EdgeS003G034082F01LogP5 : Rat := ((60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849 : Rat) / 1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849)
def q11EdgeS003G034082F01LogP6 : Rat := ((138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881 : Rat) / 1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081)
theorem q11EdgeS003G034082F01LogH6_exact : hsum (q11EdgeS003G034082F01LogY ^ 2) 6 0 = q11EdgeS003G034082F01LogH6 := by
  have hBridge1 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt2 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge6 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge8 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082F01LogH5_exact : hsum (q11EdgeS003G034082F01LogY ^ 2) 5 1 = q11EdgeS003G034082F01LogH5 := by
  have hBridge1 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt2 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge6 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge8 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2273840614822388448769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1106339665399255461805569 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH6)) = q11EdgeS003G034082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 5 0 q11EdgeS003G034082F01LogH6 q11EdgeS003G034082F01LogH5 q11EdgeS003G034082F01LogH6_exact hBridge32
theorem q11EdgeS003G034082F01LogH4_exact : hsum (q11EdgeS003G034082F01LogY ^ 2) 4 2 = q11EdgeS003G034082F01LogH4 := by
  have hBridge1 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt2 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge6 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge8 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogH4 = N3.frac (451488921663896725033340) (4056578773130603359953753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12169736319391810079861259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2273840614822388448769 : Int) * (1 : Int) * (12169736319391810079861259 : Int) = (2273840614822388448769 : Int) * 1106339665399255461805569 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH5) = N3.frac (2273840614822388448769) (12169736319391810079861259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12169736319391810079861259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4056578773130603359953753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12169736319391810079861259 + (2273840614822388448769 : Int) * 9) * (4056578773130603359953753 : Int) = (451488921663896725033340 : Int) * 9 * 12169736319391810079861259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH5)) = N3.frac (451488921663896725033340) (4056578773130603359953753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4056578773130603359953753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4056578773130603359953753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (451488921663896725033340 : Int) * 4056578773130603359953753 = (451488921663896725033340 : Int) * 4056578773130603359953753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH5)) = q11EdgeS003G034082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 4 1 q11EdgeS003G034082F01LogH5 q11EdgeS003G034082F01LogH4 q11EdgeS003G034082F01LogH5_exact hBridge32
theorem q11EdgeS003G034082F01LogH3_exact : hsum (q11EdgeS003G034082F01LogY ^ 2) 3 3 = q11EdgeS003G034082F01LogH3 := by
  have hBridge1 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt2 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge6 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge8 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogH3 = N3.frac (4495140299461586078649678789966415845456566559677) (31415678017717237677412259510238936275388024953199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F01LogH4 = N3.frac (451488921663896725033340) (4056578773130603359953753) := rfl
  have hInt19 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4056578773130603359953753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4487954002531033953916037072891276610769717850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2273840614822388448769 : Int) * (451488921663896725033340 : Int) * (4487954002531033953916037072891276610769717850457 : Int) = (1026613847221732104805959582162747812406958460 : Int) * 1106339665399255461805569 * 4056578773130603359953753 := rfl
  have hBridge23 : ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH4) = N3.frac (1026613847221732104805959582162747812406958460) (4487954002531033953916037072891276610769717850457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4487954002531033953916037072891276610769717850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31415678017717237677412259510238936275388024953199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4487954002531033953916037072891276610769717850457 + (1026613847221732104805959582162747812406958460 : Int) * 7) * (31415678017717237677412259510238936275388024953199 : Int) = (4495140299461586078649678789966415845456566559677 : Int) * 7 * 4487954002531033953916037072891276610769717850457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH4)) = N3.frac (4495140299461586078649678789966415845456566559677) (31415678017717237677412259510238936275388024953199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31415678017717237677412259510238936275388024953199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31415678017717237677412259510238936275388024953199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4495140299461586078649678789966415845456566559677 : Int) * 31415678017717237677412259510238936275388024953199 = (4495140299461586078649678789966415845456566559677 : Int) * 31415678017717237677412259510238936275388024953199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH4)) = q11EdgeS003G034082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 3 2 q11EdgeS003G034082F01LogH4 q11EdgeS003G034082F01LogH3 q11EdgeS003G034082F01LogH4_exact hBridge32
theorem q11EdgeS003G034082F01LogH2_exact : hsum (q11EdgeS003G034082F01LogY ^ 2) 2 4 = q11EdgeS003G034082F01LogH2 := by
  have hBridge1 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt2 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge6 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge8 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogH2 = N3.frac (34807516869323236972734234824106092660314896926442858974988303878741003296) (173782053532060169158262077375235336126182662379585804256660130216312826155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F01LogH3 = N3.frac (4495140299461586078649678789966415845456566559677) (31415678017717237677412259510238936275388024953199) := rfl
  have hInt19 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31415678017717237677412259510238936275388024953199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34756410706412033831652415475047067225236532475917160851332026043262565231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2273840614822388448769 : Int) * (4495140299461586078649678789966415845456566559677 : Int) * (34756410706412033831652415475047067225236532475917160851332026043262565231 : Int) = (10221232582240628216363869811805087015672890105139624731255567095687613 : Int) * 1106339665399255461805569 * 31415678017717237677412259510238936275388024953199 := rfl
  have hBridge23 : ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH3) = N3.frac (10221232582240628216363869811805087015672890105139624731255567095687613) (34756410706412033831652415475047067225236532475917160851332026043262565231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34756410706412033831652415475047067225236532475917160851332026043262565231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173782053532060169158262077375235336126182662379585804256660130216312826155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34756410706412033831652415475047067225236532475917160851332026043262565231 + (10221232582240628216363869811805087015672890105139624731255567095687613 : Int) * 5) * (173782053532060169158262077375235336126182662379585804256660130216312826155 : Int) = (34807516869323236972734234824106092660314896926442858974988303878741003296 : Int) * 5 * 34756410706412033831652415475047067225236532475917160851332026043262565231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH3)) = N3.frac (34807516869323236972734234824106092660314896926442858974988303878741003296) (173782053532060169158262077375235336126182662379585804256660130216312826155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173782053532060169158262077375235336126182662379585804256660130216312826155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173782053532060169158262077375235336126182662379585804256660130216312826155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34807516869323236972734234824106092660314896926442858974988303878741003296 : Int) * 173782053532060169158262077375235336126182662379585804256660130216312826155 = (34807516869323236972734234824106092660314896926442858974988303878741003296 : Int) * 173782053532060169158262077375235336126182662379585804256660130216312826155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH3)) = q11EdgeS003G034082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 2 3 q11EdgeS003G034082F01LogH3 q11EdgeS003G034082F01LogH2 q11EdgeS003G034082F01LogH3_exact hBridge32
theorem q11EdgeS003G034082F01LogH1_exact : hsum (q11EdgeS003G034082F01LogY ^ 2) 1 5 = q11EdgeS003G034082F01LogH1 := by
  have hBridge1 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt2 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge6 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge8 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogH1 = N3.frac (64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689) (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F01LogH2 = N3.frac (34807516869323236972734234824106092660314896926442858974988303878741003296) (173782053532060169158262077375235336126182662379585804256660130216312826155) := rfl
  have hInt19 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173782053532060169158262077375235336126182662379585804256660130216312826155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2273840614822388448769 : Int) * (34807516869323236972734234824106092660314896926442858974988303878741003296 : Int) * (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) = (79146745558582606726213049908118274661368107770567687818002284224013085078308863321312156142624 : Int) * 1106339665399255461805569 * 173782053532060169158262077375235336126182662379585804256660130216312826155 := rfl
  have hBridge23 : ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH2) = N3.frac (79146745558582606726213049908118274661368107770567687818002284224013085078308863321312156142624) (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 + (79146745558582606726213049908118274661368107770567687818002284224013085078308863321312156142624 : Int) * 3) * (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) = (64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689 : Int) * 3 * 192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH2)) = N3.frac (64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689) (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689 : Int) * 192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 = (64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689 : Int) * 192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH2)) = q11EdgeS003G034082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 1 4 q11EdgeS003G034082F01LogH2 q11EdgeS003G034082F01LogH1 q11EdgeS003G034082F01LogH2_exact hBridge32
theorem q11EdgeS003G034082F01LogH0_exact : hsum (q11EdgeS003G034082F01LogY ^ 2) 0 6 = q11EdgeS003G034082F01LogH0 := by
  have hBridge1 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt2 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge6 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge8 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F01LogH0 = N3.frac (212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796) (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F01LogH1 = N3.frac (64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689) (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195) := rfl
  have hInt19 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2273840614822388448769 : Int) * (64166473064576898721012144671344793986635568755596910703308225917684369412609438743305408658761689 : Int) * (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) = (145904332564141763284557287043433472326151983905278800076348935331860404712292515580066786850714259205923692277156410841 : Int) * 1106339665399255461805569 * 192261978957054948342857794864310027135922601943479029046470670900381068982593389639952289507857195 := rfl
  have hBridge23 : ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH1) = N3.frac (145904332564141763284557287043433472326151983905278800076348935331860404712292515580066786850714259205923692277156410841) (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 + (145904332564141763284557287043433472326151983905278800076348935331860404712292515580066786850714259205923692277156410841 : Int) * 1) * (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) = (212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796 : Int) * 1 * 212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH1)) = N3.frac (212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796) (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796 : Int) * 212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 = (212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796 : Int) * 212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F01LogY ^ 2) * q11EdgeS003G034082F01LogH1)) = q11EdgeS003G034082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 0 5 q11EdgeS003G034082F01LogH1 q11EdgeS003G034082F01LogH0 q11EdgeS003G034082F01LogH1_exact hBridge32
theorem q11EdgeS003G034082F01LogP0_exact : (q11EdgeS003G034082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F01LogP0 := by
  have hBridge1 : q11EdgeS003G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082F01LogP1_exact : (q11EdgeS003G034082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F01LogP1 := by
  have hBridge1 : q11EdgeS003G034082F01LogP1 = N3.frac (2273840614822388448769) (1106339665399255461805569) := rfl
  have hBridge2 : q11EdgeS003G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt4 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge8 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge10 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2273840614822388448769 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1 * 1106339665399255461805569 := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogP0 * (q11EdgeS003G034082F01LogY ^ 2)) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2273840614822388448769 : Int) * 1106339665399255461805569 = (2273840614822388448769 : Int) * 1106339665399255461805569 := rfl
  have hBridge19 : (q11EdgeS003G034082F01LogP0 * (q11EdgeS003G034082F01LogY ^ 2)) = q11EdgeS003G034082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 0 q11EdgeS003G034082F01LogP0 q11EdgeS003G034082F01LogP1 q11EdgeS003G034082F01LogP0_exact hBridge19
theorem q11EdgeS003G034082F01LogP2_exact : (q11EdgeS003G034082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F01LogP2 := by
  have hBridge1 : q11EdgeS003G034082F01LogP2 = N3.frac (5170351141615857507267143769000682137615361) (1223987455235736532886191928970348166573559413761) := rfl
  have hBridge2 : q11EdgeS003G034082F01LogP1 = N3.frac (2273840614822388448769) (1106339665399255461805569) := rfl
  have hBridge3 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt4 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge8 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge10 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge9.trans hBridge8
  have hInt11 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1223987455235736532886191928970348166573559413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2273840614822388448769 : Int) * (2273840614822388448769 : Int) * (1223987455235736532886191928970348166573559413761 : Int) = (5170351141615857507267143769000682137615361 : Int) * 1106339665399255461805569 * 1106339665399255461805569 := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogP1 * (q11EdgeS003G034082F01LogY ^ 2)) = N3.frac (5170351141615857507267143769000682137615361) (1223987455235736532886191928970348166573559413761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1223987455235736532886191928970348166573559413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1223987455235736532886191928970348166573559413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5170351141615857507267143769000682137615361 : Int) * 1223987455235736532886191928970348166573559413761 = (5170351141615857507267143769000682137615361 : Int) * 1223987455235736532886191928970348166573559413761 := rfl
  have hBridge19 : (q11EdgeS003G034082F01LogP1 * (q11EdgeS003G034082F01LogY ^ 2)) = q11EdgeS003G034082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 1 q11EdgeS003G034082F01LogP1 q11EdgeS003G034082F01LogP2 q11EdgeS003G034082F01LogP1_exact hBridge19
theorem q11EdgeS003G034082F01LogP3_exact : (q11EdgeS003G034082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F01LogP3 := by
  have hBridge1 : q11EdgeS003G034082F01LogP3 = N3.frac (11756554418699439441405324945223954746883920004527997717575940609) (1354145871678390928505938265261574047736488278282486786415533482205035009) := rfl
  have hBridge2 : q11EdgeS003G034082F01LogP2 = N3.frac (5170351141615857507267143769000682137615361) (1223987455235736532886191928970348166573559413761) := rfl
  have hBridge3 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt4 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge8 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge10 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge9.trans hBridge8
  have hInt11 : (1223987455235736532886191928970348166573559413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1354145871678390928505938265261574047736488278282486786415533482205035009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5170351141615857507267143769000682137615361 : Int) * (2273840614822388448769 : Int) * (1354145871678390928505938265261574047736488278282486786415533482205035009 : Int) = (11756554418699439441405324945223954746883920004527997717575940609 : Int) * 1223987455235736532886191928970348166573559413761 * 1106339665399255461805569 := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogP2 * (q11EdgeS003G034082F01LogY ^ 2)) = N3.frac (11756554418699439441405324945223954746883920004527997717575940609) (1354145871678390928505938265261574047736488278282486786415533482205035009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1354145871678390928505938265261574047736488278282486786415533482205035009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1354145871678390928505938265261574047736488278282486786415533482205035009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11756554418699439441405324945223954746883920004527997717575940609 : Int) * 1354145871678390928505938265261574047736488278282486786415533482205035009 = (11756554418699439441405324945223954746883920004527997717575940609 : Int) * 1354145871678390928505938265261574047736488278282486786415533482205035009 := rfl
  have hBridge19 : (q11EdgeS003G034082F01LogP2 * (q11EdgeS003G034082F01LogY ^ 2)) = q11EdgeS003G034082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 2 q11EdgeS003G034082F01LogP2 q11EdgeS003G034082F01LogP3 q11EdgeS003G034082F01LogP2_exact hBridge19
theorem q11EdgeS003G034082F01LogP4_exact : (q11EdgeS003G034082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F01LogP4 := by
  have hBridge1 : q11EdgeS003G034082F01LogP4 = N3.frac (26732530927608401012163465624984734680241855289412146119357142884982944290391583160321) (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121) := rfl
  have hBridge2 : q11EdgeS003G034082F01LogP3 = N3.frac (11756554418699439441405324945223954746883920004527997717575940609) (1354145871678390928505938265261574047736488278282486786415533482205035009) := rfl
  have hBridge3 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt4 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge8 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge10 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge9.trans hBridge8
  have hInt11 : (1354145871678390928505938265261574047736488278282486786415533482205035009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11756554418699439441405324945223954746883920004527997717575940609 : Int) * (2273840614822388448769 : Int) * (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 : Int) = (26732530927608401012163465624984734680241855289412146119357142884982944290391583160321 : Int) * 1354145871678390928505938265261574047736488278282486786415533482205035009 * 1106339665399255461805569 := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogP3 * (q11EdgeS003G034082F01LogY ^ 2)) = N3.frac (26732530927608401012163465624984734680241855289412146119357142884982944290391583160321) (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26732530927608401012163465624984734680241855289412146119357142884982944290391583160321 : Int) * 1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 = (26732530927608401012163465624984734680241855289412146119357142884982944290391583160321 : Int) * 1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 := rfl
  have hBridge19 : (q11EdgeS003G034082F01LogP3 * (q11EdgeS003G034082F01LogY ^ 2)) = q11EdgeS003G034082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 3 q11EdgeS003G034082F01LogP3 q11EdgeS003G034082F01LogP4 q11EdgeS003G034082F01LogP3_exact hBridge19
theorem q11EdgeS003G034082F01LogP5_exact : (q11EdgeS003G034082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F01LogP5 := by
  have hBridge1 : q11EdgeS003G034082F01LogP5 = N3.frac (60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849) (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849) := rfl
  have hBridge2 : q11EdgeS003G034082F01LogP4 = N3.frac (26732530927608401012163465624984734680241855289412146119357142884982944290391583160321) (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121) := rfl
  have hBridge3 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt4 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge8 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge10 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge9.trans hBridge8
  have hInt11 : (1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26732530927608401012163465624984734680241855289412146119357142884982944290391583160321 : Int) * (2273840614822388448769 : Int) * (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 : Int) = (60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849 : Int) * 1498145290574454142931359440501117094565630664494641784777693539483488849215013425765861996165121 * 1106339665399255461805569 := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogP4 * (q11EdgeS003G034082F01LogY ^ 2)) = N3.frac (60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849) (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849 : Int) * 1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 = (60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849 : Int) * 1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 := rfl
  have hBridge19 : (q11EdgeS003G034082F01LogP4 * (q11EdgeS003G034082F01LogY ^ 2)) = q11EdgeS003G034082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 4 q11EdgeS003G034082F01LogP4 q11EdgeS003G034082F01LogP5 q11EdgeS003G034082F01LogP4_exact hBridge19
theorem q11EdgeS003G034082F01LogP6_exact : (q11EdgeS003G034082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F01LogP6 := by
  have hBridge1 : q11EdgeS003G034082F01LogP6 = N3.frac (138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881) (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081) := rfl
  have hBridge2 : q11EdgeS003G034082F01LogP5 = N3.frac (60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849) (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849) := rfl
  have hBridge3 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hInt4 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge8 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge10 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge9.trans hBridge8
  have hInt11 : (1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60785514560191600750281185688568784841934484942765198636302995459880633285472800693693842623884449822094849 : Int) * (2273840614822388448769 : Int) * (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 : Int) = (138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881 : Int) * 1657457559493611943888684368640785572768561019601555248926640636522392231016557315722180431472178911546530299364521358849 * 1106339665399255461805569 := rfl
  have hBridge15 : (q11EdgeS003G034082F01LogP5 * (q11EdgeS003G034082F01LogY ^ 2)) = N3.frac (138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881) (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881 : Int) * 1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 = (138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881 : Int) * 1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 := rfl
  have hBridge19 : (q11EdgeS003G034082F01LogP5 * (q11EdgeS003G034082F01LogY ^ 2)) = q11EdgeS003G034082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01LogY ^ 2) 5 q11EdgeS003G034082F01LogP5 q11EdgeS003G034082F01LogP6 q11EdgeS003G034082F01LogP5_exact hBridge19
def q11EdgeS003G034082F01LogPositive : QI := ⟨((2948731943187 : Rat) / 1099511627776), ((2948731943189 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F01LogPositive_exact : logPos q11EdgeS003G034082F01LogArgument q11EdgeS003G034082F01LogK = q11EdgeS003G034082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082F01LogArgument q11EdgeS003G034082F01LogK q11EdgeS003G034082F01LogDown q11EdgeS003G034082F01LogUp q11EdgeS003G034082F01LogY q11EdgeS003G034082F01LogH0 q11EdgeS003G034082F01LogP6 q11EdgeS003G034082F01LogPositive
    q11EdgeS003G034082F01LogDown_exact q11EdgeS003G034082F01LogUp_exact q11EdgeS003G034082F01LogY_exact q11EdgeS003G034082F01LogH0_exact q11EdgeS003G034082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F01LogDown = N3.frac (502071009025) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082F01LogUp = N3.frac (1004142018051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082F01LogY = N3.frac (-47684804863) (1051826822913) := rfl
  have hBridge7 : q11EdgeS003G034082F01LogH0 = N3.frac (212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796) (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955) := rfl
  have hBridge8 : q11EdgeS003G034082F01LogP6 = N3.frac (138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881) (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (502071009025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502071009024 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1051826822913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051826822912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-47684804863 : Int) * 1 < (0 : Int) * 1051826822913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47684804862 rfl
  have hBridge16 : q11EdgeS003G034082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082F01LogY) = N3.frac (47684804863) (1051826822913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-47684804863) (1051826822913))
  have hInt18 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-47684804863 : Int) * (212852957800911007895665717929277581977624816166104869078995230622372196718503814699926555492447007907677312110724064129796 : Int) * (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 : Int) = (-10149851757248815015133472022936401931163524991106958476826050104335500242678503345287108699089076442445810547572223647667620163997948 : Int) * 1051826822913 * 212707053468346866132381160642234148505298664182199590278918881687040336313791522184346488705596293648471388418446907718955 := rfl
  have hBridge22 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0) = N3.frac (-10149851757248815015133472022936401931163524991106958476826050104335500242678503345287108699089076442445810547572223647667620163997948) (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10149851757248815015133472022936401931163524991106958476826050104335500242678503345287108699089076442445810547572223647667620163997948 : Int) * (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 : Int) = (-20299703514497630030266944045872803862327049982213916953652100208671000485357006690574217398178152884891621095144447295335240327995896 : Int) * 1 * 223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) = N3.frac (-20299703514497630030266944045872803862327049982213916953652100208671000485357006690574217398178152884891621095144447295335240327995896) (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1928746459219762084723966154913439226167955888309983930539927509286111586366724830662265669154934497881039317489427815829689826624945287899046732451802845953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47684804863 : Int) * (138216571799841314434443665759189979345206328291944796058210825342441566201867594191193757545141574804587487614690886891095290881 : Int) * (1928746459219762084723966154913439226167955888309983930539927509286111586366724830662265669154934497881039317489427815829689826624945287899046732451802845953 : Int) = (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303 : Int) * 1051826822913 * 1833711041783629190980559253648875506225237286377492936833737120612151108700126748069417408493844630182057831315894144253224294485382030915630081 := rfl
  have hBridge32 : ((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) = N3.frac (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303) (1928746459219762084723966154913439226167955888309983930539927509286111586366724830662265669154934497881039317489427815829689826624945287899046732451802845953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1051826822913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-47684804863 : Int) * (-47684804863 : Int) * (1106339665399255461805569 : Int) = (2273840614822388448769 : Int) * 1051826822913 * 1051826822913 := rfl
  have hBridge37 : (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) = N3.frac (2273840614822388448769) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082F01LogY ^ 2) = (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogY) := pow_two q11EdgeS003G034082F01LogY
  have hBridge39 : (q11EdgeS003G034082F01LogY ^ 2) = N3.frac (2273840614822388448769) (1106339665399255461805569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1106339665399255461805569 - (2273840614822388448769 : Int) * 1) * (1106339665399255461805569 : Int) = (1104065824784433073356800 : Int) * 1 * 1106339665399255461805569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2)) = N3.frac (1104065824784433073356800) (1106339665399255461805569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1928746459219762084723966154913439226167955888309983930539927509286111586366724830662265669154934497881039317489427815829689826624945287899046732451802845953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1106339665399255461805569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1924782340268023992204612521812685229260334965968206870616377510908408941713011748240182251434552135585180795044442729497095335385682892256103474409347481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1104065824784433073356800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303 : Int) * 1106339665399255461805569 * (1924782340268023992204612521812685229260334965968206870616377510908408941713011748240182251434552135585180795044442729497095335385682892256103474409347481600 : Int) = (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303 : Int) * 1928746459219762084723966154913439226167955888309983930539927509286111586366724830662265669154934497881039317489427815829689826624945287899046732451802845953 * (1104065824784433073356800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))) = N3.frac (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303) (1924782340268023992204612521812685229260334965968206870616377510908408941713011748240182251434552135585180795044442729497095335385682892256103474409347481600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1924782340268023992204612521812685229260334965968206870616377510908408941713011748240182251434552135585180795044442729497095335385682892256103474409347481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303 : Int) * (962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 : Int) = (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303 : Int) * 1 * 1924782340268023992204612521812685229260334965968206870616377510908408941713011748240182251434552135585180795044442729497095335385682892256103474409347481600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2)))) = N3.frac (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303) (962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G034082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G034082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G034082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1004142018051 : Int) * 549755813888 - (502071009025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G034082F01LogUp - q11EdgeS003G034082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1004142018050 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (502071009025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1004142018050 : Int) = (1 : Int) * 1099511627776 * (502071009025 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082F01LogUp - q11EdgeS003G034082F01LogDown) / q11EdgeS003G034082F01LogDown) = N3.frac (1) (1004142018050) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20299703514497630030266944045872803862327049982213916953652100208671000485357006690574217398178152884891621095144447295335240327995896 : Int) * 962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 - (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303 : Int) * 223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915) * (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) = (-6723662671083984705950838255676332729775938132145732399335377132463272861244305354525366475869358309839394989934088284154117631027464791859023119809746389171 : Int) * 223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 * 962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) = N3.frac (-6723662671083984705950838255676332729775938132145732399335377132463272861244305354525366475869358309839394989934088284154117631027464791859023119809746389171) (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6723662671083984705950838255676332729775938132145732399335377132463272861244305354525366475869358309839394989934088284154117631027464791859023119809746389171 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600) * (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 : Int) = (3790599536715746867779938630549973089530059266988446773820751606830238780028851621217033690613133680094902261092154726074578771564768852114395002188100324402258235070106201 : Int) * 74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) + ((q11EdgeS003G034082F01LogK : Rat) * L2.lo)) = N3.frac (3790599536715746867779938630549973089530059266988446773820751606830238780028851621217033690613133680094902261092154726074578771564768852114395002188100324402258235070106201) (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20299703514497630030266944045872803862327049982213916953652100208671000485357006690574217398178152884891621095144447295335240327995896 : Int) * 962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 + (6590830255108261773171871407693368914021164279074103694804114795368501236316152295170346641563809908265271704117964273466283677998708354303 : Int) * 223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915) * (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) = (-6723662671083983690962978969004019661307741347366919640076078155051303861410626867776176083181904853606012189107362411302275196860966678051336708008659826509 : Int) * 223730984260796901614282596269856623068564121692945904411125566845326574511014358604195325116374587351459861739156994747797733558415915 * 962391170134011996102306260906342614630167482984103435308188755454204470856505874120091125717276067792590397522221364748547667692841446128051737204673740800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) = N3.frac (-6723662671083983690962978969004019661307741347366919640076078155051303861410626867776176083181904853606012189107362411302275196860966678051336708008659826509) (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1004142018050 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6723662671083983690962978969004019661307741347366919640076078155051303861410626867776176083181904853606012189107362411302275196860966678051336708008659826509 : Int) * 1004142018050 + (1 : Int) * 74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600) * (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) = (-6723662671010185245356424337784962507453200102949244217226785343786567110192696152028501418580962635639605821356193231345050673977016467466531480962957489997 : Int) * 74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 * 1004142018050 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) + ((q11EdgeS003G034082F01LogUp - q11EdgeS003G034082F01LogDown) / q11EdgeS003G034082F01LogDown)) = N3.frac (-6723662671010185245356424337784962507453200102949244217226785343786567110192696152028501418580962635639605821356193231345050673977016467466531480962957489997) (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6723662671010185245356424337784962507453200102949244217226785343786567110192696152028501418580962635639605821356193231345050673977016467466531480962957489997 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600) * (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 : Int) = (3790599536717154480788262879784986019773022072880545042471086601593342448415817016938025970320321322829978731186812930757676320993466295213131656860650221874285821722080679 : Int) * 74104120100318923699877582089788381326522896189775964518730534169973744255950952307247016680230257220029460609211045085638170412348791351859983764759878041600 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) + ((q11EdgeS003G034082F01LogUp - q11EdgeS003G034082F01LogDown) / q11EdgeS003G034082F01LogDown)) + ((q11EdgeS003G034082F01LogK : Rat) * L2.hi)) = N3.frac (3790599536717154480788262879784986019773022072880545042471086601593342448415817016938025970320321322829978731186812930757676320993466295213131656860650221874285821722080679) (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2948731943187 : Int) * 1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 ≤ (3790599536715746867779938630549973089530059266988446773820751606830238780028851621217033690613133680094902261092154726074578771564768852114395002188100324402258235070106201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773487251014462148939965614214783757827919788375143964835190419818403086266957216777549616397073029502280634698624612520413126314564275041950854201822252233318538701438976 rfl
  have hInt115 : (3790599536715746867779938630549973089530059266988446773820751606830238780028851621217033690613133680094902261092154726074578771564768852114395002188100324402258235070106201 : Int) * 1099511627776 < ((2948731943187 : Int)+1) * 1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639936670576703845701864488510977299577988723545326549819551519153569269689138522725300280610492606560903352140880489363249486836009290476618782424609747766681461298561023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) + ((q11EdgeS003G034082F01LogK : Rat) * L2.lo))) = N3.frac (2948731943187) 1099511627776 := root129_rdn_cert (2948731943187 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2948731943189 : Int)-1) * 1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 < (3790599536717154480788262879784986019773022072880545042471086601593342448415817016938025970320321322829978731186812930757676320993466295213131656860650221874285821722080679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 907750199484563668700325215336596575867302456335854109856998414835665240483068072053677430105777759052924081325492316780495022065067377695515251626349479122666848889339903 rfl
  have hInt119 : (3790599536717154480788262879784986019773022072880545042471086601593342448415817016938025970320321322829978731186812930757676320993466295213131656860650221874285821722080679 : Int) * 1099511627776 ≤ (2948731943189 : Int) * 1413423921591165994641830102725761057405908511920470514654741938971972355956095739502849897007565636063183986839505101883662613150573565518569636626432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505673722106602325941504887389164481538606055584616404797743524136307115473027667449172466901787877010259905514012785103167591085506187823054385000082520877333151110660096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) + ((q11EdgeS003G034082F01LogUp - q11EdgeS003G034082F01LogDown) / q11EdgeS003G034082F01LogDown)) + ((q11EdgeS003G034082F01LogK : Rat) * L2.hi))) = N3.frac (2948731943189) 1099511627776 := root129_rup_cert (2948731943189 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082F01LogPositive.lo = N3.frac (2948731943187) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G034082F01LogPositive.hi = N3.frac (2948731943189) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2948731943187 : Int) * 1099511627776 = (2948731943187 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) + ((q11EdgeS003G034082F01LogK : Rat) * L2.lo))) = q11EdgeS003G034082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2948731943189 : Int) * 1099511627776 = (2948731943189 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082F01LogY * q11EdgeS003G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F01LogY) * q11EdgeS003G034082F01LogP6) / ((1 : Rat) - (q11EdgeS003G034082F01LogY ^ 2))))) + ((q11EdgeS003G034082F01LogUp - q11EdgeS003G034082F01LogDown) / q11EdgeS003G034082F01LogDown)) + ((q11EdgeS003G034082F01LogK : Rat) * L2.hi))) = q11EdgeS003G034082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082F01LogValue : QI := ⟨((2948731943187 : Rat) / 1099511627776), ((2948731943189 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F01LogValue_exact : logI q11EdgeS003G034082F01LogArgument = q11EdgeS003G034082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082F01LogArgument q11EdgeS003G034082F01LogK q11EdgeS003G034082F01LogPositive q11EdgeS003G034082F01LogValue q11EdgeS003G034082F01LogK_exact q11EdgeS003G034082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F01LogArgument = N3.frac (24989242585395379058026944619678554423193241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (24989242585395379058026944619678554423193241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24989242585395379058026944619678554423193240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F01LogPositive.lo = N3.frac (2948731943187) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082F01LogPositive.hi = N3.frac (2948731943189) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082F01LogValue.lo = N3.frac (2948731943187) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082F01LogValue.hi = N3.frac (2948731943189) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2948731943187 : Int) * 1099511627776 = (2948731943187 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082F01LogPositive.lo = q11EdgeS003G034082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2948731943189 : Int) * 1099511627776 = (2948731943189 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082F01LogPositive.hi = q11EdgeS003G034082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082F01AtanMagnitude : Rat := ((4960927252217125557829 : Rat) / 615177522025000000000)
def q11EdgeS003G034082F01AtanReduced : Rat := ((615177522025000000000 : Rat) / 4960927252217125557829)
def q11EdgeS003G034082F01AtanRatio : Rat := ((615177522025000000000 : Rat) / 4960927252217125557829)
def q11EdgeS003G034082F01AtanDown : Rat := ((68172219045 : Rat) / 549755813888)
def q11EdgeS003G034082F01AtanUp : Rat := ((136344438091 : Rat) / 1099511627776)
def q11EdgeS003G034082F01AtanIndex : Nat := 0
theorem q11EdgeS003G034082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082F01AtanArgument = q11EdgeS003G034082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082F01AtanArgument = N3.frac (4960927252217125557829) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (4960927252217125557829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4960927252217125557829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082F01AtanMagnitude = N3.frac (4960927252217125557829) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4960927252217125557829 : Int) * 615177522025000000000 = (4960927252217125557829 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082F01AtanArgument = q11EdgeS003G034082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082F01AtanMagnitude = q11EdgeS003G034082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G034082F01AtanMagnitude = N3.frac (4960927252217125557829) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (4960927252217125557829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4345749730192125557828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (4960927252217125557829 : Int) = (615177522025000000000 : Int) * 1 * (4960927252217125557829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082F01AtanMagnitude) = N3.frac (615177522025000000000) (4960927252217125557829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082F01AtanReduced = N3.frac (615177522025000000000) (4960927252217125557829) := rfl
  have hInt14 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 4960927252217125557829 = (615177522025000000000 : Int) * 4960927252217125557829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082F01AtanMagnitude) = q11EdgeS003G034082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082F01AtanIndex_exact : atIdx q11EdgeS003G034082F01AtanReduced = q11EdgeS003G034082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G034082F01AtanReduced = N3.frac (615177522025000000000) (4960927252217125557829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4960927252217125557829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4960927252217125557828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (615177522025000000000 : Int) * 8 < (1 : Int) * 4960927252217125557829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39507076017125557828 rfl
  have hBridge13 : q11EdgeS003G034082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G034082F01AtanIndex]
theorem q11EdgeS003G034082F01AtanRatio_exact : (q11EdgeS003G034082F01AtanReduced - (q11EdgeS003G034082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082F01AtanReduced * ((q11EdgeS003G034082F01AtanIndex : Rat) / 4)) = q11EdgeS003G034082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G034082F01AtanReduced = N3.frac (615177522025000000000) (4960927252217125557829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G034082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G034082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G034082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 1 - (0 : Int) * 4960927252217125557829) * (4960927252217125557829 : Int) = (615177522025000000000 : Int) * 4960927252217125557829 * 1 := rfl
  have hBridge16 : (q11EdgeS003G034082F01AtanReduced - ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (615177522025000000000) (4960927252217125557829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4960927252217125557829 * 1 := rfl
  have hBridge22 : (q11EdgeS003G034082F01AtanReduced * ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082F01AtanReduced * ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (615177522025000000000 : Int) * 1 * (4960927252217125557829 : Int) = (615177522025000000000 : Int) * 4960927252217125557829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F01AtanReduced - ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F01AtanReduced * ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (615177522025000000000) (4960927252217125557829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082F01AtanRatio = N3.frac (615177522025000000000) (4960927252217125557829) := rfl
  have hInt35 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4960927252217125557829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (615177522025000000000 : Int) * 4960927252217125557829 = (615177522025000000000 : Int) * 4960927252217125557829 := rfl
  have hBridge38 : ((q11EdgeS003G034082F01AtanReduced - ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F01AtanReduced * ((q11EdgeS003G034082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082F01AtanDown_exact : rdn q11EdgeS003G034082F01AtanRatio = q11EdgeS003G034082F01AtanDown := by
  have hBridge1 : q11EdgeS003G034082F01AtanRatio = N3.frac (615177522025000000000) (4960927252217125557829) := rfl
  have hInt2 : 0 < (4960927252217125557829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136344438090 : Int) * 4960927252217125557829 ≤ (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4002150909227194693390 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 < ((136344438090 : Int)+1) * 4960927252217125557829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958776342989930864438 rfl
  have hBridge5 : (rdn q11EdgeS003G034082F01AtanRatio) = N3.frac (136344438090) 1099511627776 := root129_rdn_cert (136344438090 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136344438090 : Int) * 549755813888 = (68172219045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082F01AtanRatio) = q11EdgeS003G034082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082F01AtanUp_exact : rup q11EdgeS003G034082F01AtanRatio = q11EdgeS003G034082F01AtanUp := by
  have hBridge1 : q11EdgeS003G034082F01AtanRatio = N3.frac (615177522025000000000) (4960927252217125557829) := rfl
  have hInt2 : 0 < (4960927252217125557829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136344438091 : Int)-1) * 4960927252217125557829 < (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4002150909227194693389 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 ≤ (136344438091 : Int) * 4960927252217125557829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 958776342989930864439 rfl
  have hBridge5 : (rup q11EdgeS003G034082F01AtanRatio) = N3.frac (136344438091) 1099511627776 := root129_rup_cert (136344438091 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F01AtanUp = N3.frac (136344438091) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136344438091 : Int) * 1099511627776 = (136344438091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082F01AtanRatio) = q11EdgeS003G034082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082F01AtanH0 : Rat := ((27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039 : Rat) / (11 * 2 ^ 390))
def q11EdgeS003G034082F01AtanH1 : Rat := ((90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771 : Rat) / (33 * 2 ^ 312))
def q11EdgeS003G034082F01AtanH2 : Rat := ((300380745915073420355921612942508402479276308987842033072907123408794899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS003G034082F01AtanH3 : Rat := ((992916382520376009342874839544994369556237982871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G034082F01AtanH4 : Rat := ((3282718940894555084033759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G034082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F01AtanP1 : Rat := ((4647451449519460712025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G034082F01AtanP2 : Rat := ((21598804975640536478868155379787519979600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G034082F01AtanP3 : Rat := ((100379397491928751573388512459516493400994134519367879137635015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G034082F01AtanP4 : Rat := ((466508376375754395598303280552816216820025150161848795422538193449293918816134500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G034082F01AtanP5 : Rat := ((2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G034082F01AtanP6 : Rat := ((10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G034082F01AtanH6_exact : hsum (-q11EdgeS003G034082F01AtanDown ^ 2) 6 0 = q11EdgeS003G034082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge8 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (-4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082F01AtanH5_exact : hsum (-q11EdgeS003G034082F01AtanDown ^ 2) 5 1 = q11EdgeS003G034082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge8 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (-4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4647451449519460712025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH6)) = q11EdgeS003G034082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F01AtanDown ^ 2) 5 0 q11EdgeS003G034082F01AtanH6 q11EdgeS003G034082F01AtanH5 q11EdgeS003G034082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f4b412603bc6b3a : q11EdgeS003G034082F01AtanH4 = N3.frac (3282718940894555084033759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanH4_exact : hsum (-q11EdgeS003G034082F01AtanDown ^ 2) 4 2 = q11EdgeS003G034082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge8 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (-4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F01AtanH4 = N3.frac (3282718940894555084033759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f4b412603bc6b3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4647451449519460712025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4647451449519460712025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH5) = N3.frac (-4647451449519460712025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4647451449519460712025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3282718940894555084033759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH5)) = N3.frac (3282718940894555084033759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3282718940894555084033759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3282718940894555084033759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH5)) = q11EdgeS003G034082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F01AtanDown ^ 2) 4 1 q11EdgeS003G034082F01AtanH5 q11EdgeS003G034082F01AtanH4 q11EdgeS003G034082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fc133857912592b : q11EdgeS003G034082F01AtanH3 = N3.frac (992916382520376009342874839544994369556237982871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanH3_exact : hsum (-q11EdgeS003G034082F01AtanDown ^ 2) 3 3 = q11EdgeS003G034082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge8 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (-4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F01AtanH3 = N3.frac (992916382520376009342874839544994369556237982871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7fc133857912592b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F01AtanH4 = N3.frac (3282718940894555084033759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f4b412603bc6b3a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4647451449519460712025 : Int) * (3282718940894555084033759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1695141877802820988879783278207172351030805775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH4) = N3.frac (-1695141877802820988879783278207172351030805775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1695141877802820988879783278207172351030805775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (992916382520376009342874839544994369556237982871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH4)) = N3.frac (992916382520376009342874839544994369556237982871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (992916382520376009342874839544994369556237982871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (992916382520376009342874839544994369556237982871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH4)) = q11EdgeS003G034082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F01AtanDown ^ 2) 3 2 q11EdgeS003G034082F01AtanH4 q11EdgeS003G034082F01AtanH3 q11EdgeS003G034082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41f6266ede8dfaec : q11EdgeS003G034082F01AtanH2 = N3.frac (300380745915073420355921612942508402479276308987842033072907123408794899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanH2_exact : hsum (-q11EdgeS003G034082F01AtanDown ^ 2) 2 4 = q11EdgeS003G034082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge8 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (-4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F01AtanH2 = N3.frac (300380745915073420355921612942508402479276308987842033072907123408794899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41f6266ede8dfaec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F01AtanH3 = N3.frac (992916382520376009342874839544994369556237982871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7fc133857912592b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4647451449519460712025 : Int) * (992916382520376009342874839544994369556237982871 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-659218668742277258241528999536143485714497157530995070848788487674825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH3) = N3.frac (-659218668742277258241528999536143485714497157530995070848788487674825) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-659218668742277258241528999536143485714497157530995070848788487674825 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (300380745915073420355921612942508402479276308987842033072907123408794899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH3)) = N3.frac (300380745915073420355921612942508402479276308987842033072907123408794899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (300380745915073420355921612942508402479276308987842033072907123408794899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (300380745915073420355921612942508402479276308987842033072907123408794899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH3)) = q11EdgeS003G034082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F01AtanDown ^ 2) 2 3 q11EdgeS003G034082F01AtanH3 q11EdgeS003G034082F01AtanH2 q11EdgeS003G034082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2dbda14a37c46910 : q11EdgeS003G034082F01AtanH1 = N3.frac (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771) (((33 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanH1_exact : hsum (-q11EdgeS003G034082F01AtanDown ^ 2) 1 5 = q11EdgeS003G034082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge8 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (-4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F01AtanH1 = N3.frac (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2dbda14a37c46910
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F01AtanH2 = N3.frac (300380745915073420355921612942508402479276308987842033072907123408794899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41f6266ede8dfaec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4647451449519460712025 : Int) * (300380745915073420355921612942508402479276308987842033072907123408794899 : Int) * (((11 * 2 ^ 312 : Nat) : Int) : Int) = (-279200986602148958905231728983663399756237948963669665352265292579380321152797158876345592095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH2) = N3.frac (-279200986602148958905231728983663399756237948963669665352265292579380321152797158876345592095) (((11 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 312 : Nat) : Int) + (-279200986602148958905231728983663399756237948963669665352265292579380321152797158876345592095 : Int) * 3) * (((33 * 2 ^ 312 : Nat) : Int) : Int) = (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771 : Int) * 3 * ((11 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH2)) = N3.frac (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771) (((33 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771 : Int) * ((33 * 2 ^ 312 : Nat) : Int) = (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771 : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH2)) = q11EdgeS003G034082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F01AtanDown ^ 2) 1 4 q11EdgeS003G034082F01AtanH2 q11EdgeS003G034082F01AtanH1 q11EdgeS003G034082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b6c9b684226c442b : q11EdgeS003G034082F01AtanH0 = N3.frac (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039) (((11 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanH0_exact : hsum (-q11EdgeS003G034082F01AtanDown ^ 2) 0 6 = q11EdgeS003G034082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge8 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (-4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F01AtanH0 = N3.frac (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b6c9b684226c442b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F01AtanH1 = N3.frac (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2dbda14a37c46910
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4647451449519460712025 : Int) * (90943089989920158226195393750021952225066246098121414712605148208372862878678507157170115396771 : Int) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (-140884531799144399007519542635248395298118179237306136744983580902457465516264919903464384019716080199745693015290425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH1) = N3.frac (-140884531799144399007519542635248395298118179237306136744983580902457465516264919903464384019716080199745693015290425) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 390 : Nat) : Int) + (-140884531799144399007519542635248395298118179237306136744983580902457465516264919903464384019716080199745693015290425 : Int) * 1) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039 : Int) * 1 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH1)) = N3.frac (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) = (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F01AtanDown ^ 2)) * q11EdgeS003G034082F01AtanH1)) = q11EdgeS003G034082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F01AtanDown ^ 2) 0 5 q11EdgeS003G034082F01AtanH1 q11EdgeS003G034082F01AtanH0 q11EdgeS003G034082F01AtanH1_exact hBridge33
theorem q11EdgeS003G034082F01AtanP0_exact : (q11EdgeS003G034082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56564e03d5db34f8 : q11EdgeS003G034082F01AtanP1 = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanP1_exact : (q11EdgeS003G034082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G034082F01AtanP1 = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_56564e03d5db34f8
  have hBridge2 : q11EdgeS003G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge10 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4647451449519460712025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01AtanP0 * (q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4647451449519460712025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4647451449519460712025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F01AtanP0 * (q11EdgeS003G034082F01AtanDown ^ 2)) = q11EdgeS003G034082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01AtanDown ^ 2) 0 q11EdgeS003G034082F01AtanP0 q11EdgeS003G034082F01AtanP1 q11EdgeS003G034082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af43bc8ce2c92ee0 : q11EdgeS003G034082F01AtanP2 = N3.frac (21598804975640536478868155379787519979600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanP2_exact : (q11EdgeS003G034082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G034082F01AtanP2 = N3.frac (21598804975640536478868155379787519979600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_af43bc8ce2c92ee0
  have hBridge2 : q11EdgeS003G034082F01AtanP1 = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_56564e03d5db34f8
  have hBridge3 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge10 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4647451449519460712025 : Int) * (4647451449519460712025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (21598804975640536478868155379787519979600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01AtanP1 * (q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (21598804975640536478868155379787519979600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21598804975640536478868155379787519979600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (21598804975640536478868155379787519979600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F01AtanP1 * (q11EdgeS003G034082F01AtanDown ^ 2)) = q11EdgeS003G034082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01AtanDown ^ 2) 1 q11EdgeS003G034082F01AtanP1 q11EdgeS003G034082F01AtanP2 q11EdgeS003G034082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1556b5180ce6c1f : q11EdgeS003G034082F01AtanP3 = N3.frac (100379397491928751573388512459516493400994134519367879137635015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanP3_exact : (q11EdgeS003G034082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G034082F01AtanP3 = N3.frac (100379397491928751573388512459516493400994134519367879137635015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1556b5180ce6c1f
  have hBridge2 : q11EdgeS003G034082F01AtanP2 = N3.frac (21598804975640536478868155379787519979600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_af43bc8ce2c92ee0
  have hBridge3 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge10 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21598804975640536478868155379787519979600625 : Int) * (4647451449519460712025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (100379397491928751573388512459516493400994134519367879137635015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01AtanP2 * (q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (100379397491928751573388512459516493400994134519367879137635015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100379397491928751573388512459516493400994134519367879137635015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (100379397491928751573388512459516493400994134519367879137635015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F01AtanP2 * (q11EdgeS003G034082F01AtanDown ^ 2)) = q11EdgeS003G034082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01AtanDown ^ 2) 2 q11EdgeS003G034082F01AtanP2 q11EdgeS003G034082F01AtanP3 q11EdgeS003G034082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f33e489bcd7a2bd8 : q11EdgeS003G034082F01AtanP4 = N3.frac (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanP4_exact : (q11EdgeS003G034082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G034082F01AtanP4 = N3.frac (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f33e489bcd7a2bd8
  have hBridge2 : q11EdgeS003G034082F01AtanP3 = N3.frac (100379397491928751573388512459516493400994134519367879137635015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1556b5180ce6c1f
  have hBridge3 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge10 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100379397491928751573388512459516493400994134519367879137635015625 : Int) * (4647451449519460712025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01AtanP3 * (q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F01AtanP3 * (q11EdgeS003G034082F01AtanDown ^ 2)) = q11EdgeS003G034082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01AtanDown ^ 2) 3 q11EdgeS003G034082F01AtanP3 q11EdgeS003G034082F01AtanP4 q11EdgeS003G034082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00fb6c2de9778f21 : q11EdgeS003G034082F01AtanP5 = N3.frac (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanP5_exact : (q11EdgeS003G034082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G034082F01AtanP5 = N3.frac (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00fb6c2de9778f21
  have hBridge2 : q11EdgeS003G034082F01AtanP4 = N3.frac (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f33e489bcd7a2bd8
  have hBridge3 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge10 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466508376375754395598303280552816216820025150161848795422538193449293918816134500390625 : Int) * (4647451449519460712025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01AtanP4 * (q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F01AtanP4 * (q11EdgeS003G034082F01AtanDown ^ 2)) = q11EdgeS003G034082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01AtanDown ^ 2) 4 q11EdgeS003G034082F01AtanP4 q11EdgeS003G034082F01AtanP5 q11EdgeS003G034082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ecc7e2f8482cb4e : q11EdgeS003G034082F01AtanP6 = N3.frac (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanP6_exact : (q11EdgeS003G034082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G034082F01AtanP6 = N3.frac (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1ecc7e2f8482cb4e
  have hBridge2 : q11EdgeS003G034082F01AtanP5 = N3.frac (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_00fb6c2de9778f21
  have hBridge3 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68172219045 : Int) * (68172219045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4647451449519460712025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F01AtanDown ^ 2) = (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanDown) := pow_two q11EdgeS003G034082F01AtanDown
  have hBridge10 : (q11EdgeS003G034082F01AtanDown ^ 2) = N3.frac (4647451449519460712025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2168075030000469907649229870430657395888783303944423814586861213664343581730860058221032994896706703134765625 : Int) * (4647451449519460712025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F01AtanP5 * (q11EdgeS003G034082F01AtanDown ^ 2)) = N3.frac (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F01AtanP5 * (q11EdgeS003G034082F01AtanDown ^ 2)) = q11EdgeS003G034082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F01AtanDown ^ 2) 5 q11EdgeS003G034082F01AtanP5 q11EdgeS003G034082F01AtanP6 q11EdgeS003G034082F01AtanP5_exact hBridge19
def q11EdgeS003G034082F01AtanSeries : QI := ⟨((7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Rat) / (143 * 2 ^ 507)), ((7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS003G034082F01AtanShifted : QI := ⟨((7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Rat) / (143 * 2 ^ 507)), ((7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS003G034082F01AtanPositive : QI := ⟨((8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817 : Rat) / (13637542724609375 * 2 ^ 507)), ((8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS003G034082F01AtanValue : QI := ⟨((795728436045 : Rat) / 549755813888), ((1591456872093 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e510c3bbeb0eb686 : q11EdgeS003G034082F01AtanSeries.lo = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a3644dd57287537 : q11EdgeS003G034082F01AtanSeries.hi = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanSeries_exact : atser q11EdgeS003G034082F01AtanRatio = q11EdgeS003G034082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082F01AtanRatio q11EdgeS003G034082F01AtanDown q11EdgeS003G034082F01AtanUp q11EdgeS003G034082F01AtanH0 q11EdgeS003G034082F01AtanP6 q11EdgeS003G034082F01AtanSeries
    q11EdgeS003G034082F01AtanDown_exact q11EdgeS003G034082F01AtanUp_exact q11EdgeS003G034082F01AtanH0_exact q11EdgeS003G034082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F01AtanDown = N3.frac (68172219045) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082F01AtanUp = N3.frac (136344438091) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082F01AtanH0 = N3.frac (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b6c9b684226c442b
  have hBridge7 : q11EdgeS003G034082F01AtanP6 = N3.frac (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1ecc7e2f8482cb4e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (68172219045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68172219045 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (68172219045 : Int) * (27598127830462568966436924687865855723478018267170368317490614975686530661617771350532179059419264530928120412160708039 : Int) * (((11 * 2 ^ 429 : Nat) : Int) : Int) = (1881425615690204875253357282997359369957310410552049681273298308854259517519915482573205188159892172095231001887955470177000402755 : Int) * 549755813888 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanH0) = N3.frac (1881425615690204875253357282997359369957310410552049681273298308854259517519915482573205188159892172095231001887955470177000402755) (((11 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68172219045 : Int) * (10076023440842632141792976879379095910982700393020739555349717869559909685808871081915715502168639927171740801519616276093994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (686904877111678517744668318863652270037576472398617446195196868182588900851379487400524295441742693644884761255159149638226965563634033203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanP6) = N3.frac (686904877111678517744668318863652270037576472398617446195196868182588900851379487400524295441742693644884761255159149638226965563634033203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (686904877111678517744668318863652270037576472398617446195196868182588900851379487400524295441742693644884761255159149638226965563634033203125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (686904877111678517744668318863652270037576472398617446195196868182588900851379487400524295441742693644884761255159149638226965563634033203125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanP6) / (13 : Rat)) = N3.frac (686904877111678517744668318863652270037576472398617446195196868182588900851379487400524295441742693644884761255159149638226965563634033203125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((1881425615690204875253357282997359369957310410552049681273298308854259517519915482573205188159892172095231001887955470177000402755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (686904877111678517744668318863652270037576472398617446195196868182588900851379487400524295441742693644884761255159149638226965563634033203125 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanH0) - ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanP6) / (13 : Rat))) = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((1881425615690204875253357282997359369957310410552049681273298308854259517519915482573205188159892172095231001887955470177000402755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (686904877111678517744668318863652270037576472398617446195196868182588900851379487400524295441742693644884761255159149638226965563634033203125 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (7392138014607333524390837721047101040865152710942355206997008587005154983369026807658491870008711784577832216731114356977504850265680507207180809419457735 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanH0) + ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanP6) / (13 : Rat))) = N3.frac (7392138014607333524390837721047101040865152710942355206997008587005154983369026807658491870008711784577832216731114356977504850265680507207180809419457735) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((136344438091 : Int) * 549755813888 - (68172219045 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G034082F01AtanUp - q11EdgeS003G034082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((7392138014607333524390837721047101040865152710942355206997008587005154983369026807658491870008711784577832216731114356977504850265680507207180809419457735 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 507 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * ((143 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanH0) + ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F01AtanUp - q11EdgeS003G034082F01AtanDown)) = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082F01AtanSeries.lo = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e510c3bbeb0eb686
  have hBridge52 : q11EdgeS003G034082F01AtanSeries.hi = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a3644dd57287537
  have hInt53 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanH0) - ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanP6) / (13 : Rat))) = q11EdgeS003G034082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanH0) + ((q11EdgeS003G034082F01AtanDown * q11EdgeS003G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F01AtanUp - q11EdgeS003G034082F01AtanDown)) = q11EdgeS003G034082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_12c5eb93579c3390 : q11EdgeS003G034082F01AtanShifted.lo = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f9147312533a716 : q11EdgeS003G034082F01AtanShifted.hi = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanShifted_exact : atanS q11EdgeS003G034082F01AtanReduced = q11EdgeS003G034082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082F01AtanReduced q11EdgeS003G034082F01AtanRatio q11EdgeS003G034082F01AtanIndex q11EdgeS003G034082F01AtanSeries q11EdgeS003G034082F01AtanShifted
    q11EdgeS003G034082F01AtanIndex_exact q11EdgeS003G034082F01AtanRatio_exact q11EdgeS003G034082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F01AtanSeries.lo = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e510c3bbeb0eb686
  have hBridge5 : q11EdgeS003G034082F01AtanSeries.hi = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a3644dd57287537
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G034082F01AtanSeries.lo) = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G034082F01AtanSeries.hi) = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G034082F01AtanShifted.lo = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12c5eb93579c3390
  have hBridge17 : q11EdgeS003G034082F01AtanShifted.hi = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f9147312533a716
  have hInt18 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G034082F01AtanSeries.lo) = q11EdgeS003G034082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G034082F01AtanSeries.hi) = q11EdgeS003G034082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G034082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a2933a08eb230e6e : q11EdgeS003G034082F01AtanPositive.lo = N3.frac (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8f2c5d7f7f7c19b : q11EdgeS003G034082F01AtanPositive.hi = N3.frac (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F01AtanPositive_exact : atanP q11EdgeS003G034082F01AtanMagnitude = q11EdgeS003G034082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082F01AtanMagnitude q11EdgeS003G034082F01AtanReduced q11EdgeS003G034082F01AtanShifted q11EdgeS003G034082F01AtanPositive
    q11EdgeS003G034082F01AtanReduced_exact q11EdgeS003G034082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F01AtanMagnitude = N3.frac (4960927252217125557829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (4960927252217125557829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4345749730192125557828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082F01AtanShifted.lo = N3.frac (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12c5eb93579c3390
  have hBridge24 : q11EdgeS003G034082F01AtanShifted.hi = N3.frac (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f9147312533a716
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (7392138014661826937805777526843923355789520726289285081801829250405162239866393526243846665379464198242148543864397468690195419976868136665449635688842439 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817 : Int) * 100000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F01AtanShifted.hi) = N3.frac (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (7392138014592221617094380793656718337850152361001528524604239003188860652269009851839761521285900250078113877470926892229891348973639513964780860688988985 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319 : Int) * 200000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F01AtanShifted.lo) = N3.frac (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082F01AtanPositive.lo = N3.frac (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2933a08eb230e6e
  have hBridge46 : q11EdgeS003G034082F01AtanPositive.hi = N3.frac (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8f2c5d7f7f7c19b
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F01AtanShifted.hi) = q11EdgeS003G034082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F01AtanShifted.lo) = q11EdgeS003G034082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082F01AtanValue_exact : atanI q11EdgeS003G034082F01AtanArgument = q11EdgeS003G034082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082F01AtanArgument q11EdgeS003G034082F01AtanMagnitude q11EdgeS003G034082F01AtanPositive q11EdgeS003G034082F01AtanValue
    q11EdgeS003G034082F01AtanMagnitude_exact q11EdgeS003G034082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F01AtanArgument = N3.frac (4960927252217125557829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (4960927252217125557829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4960927252217125557829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F01AtanPositive.lo = N3.frac (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2933a08eb230e6e
  have hBridge10 : q11EdgeS003G034082F01AtanPositive.hi = N3.frac (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8f2c5d7f7f7c19b
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1591456872090 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4675574788116415052988628200206124763817423860065714828473972025982234550916668070542720679321162924990300785501418787803155293577265148431739751963161678447639099604992 rfl
  have hInt13 : (8270637251176065289014961582581012716080188743062016681891785020453838727375364804516808619865939605790598292868467893511963447236483019593095383686683824393457290787817 : Int) * 1099511627776 < ((1591456872090 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1038473758381977127332247369207286842224810180268248366058628872916045879819030920525487611726252779020646429223203894744672681106104128992893786187238321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS003G034082F01AtanPositive.lo) = N3.frac (1591456872090) 1099511627776 := root129_rdn_cert (1591456872090 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1591456872093 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 546124603560298874955216006215591908326873113624763479372601133226156855872114100939269242744245867455202717872261499263061378286042952093809575899100431907781601132543 rfl
  have hInt17 : (8270637251182703369708299732760099393811032810286654517547803976377888379201354956915131994532203163551499891345177004241443544085407934944908923031369654049318251447319 : Int) * 1099511627776 ≤ (1591456872093 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5167923942938093305365659563197819697715360926709199715159999765672123574863584890128939048303169836555744496852361183284766596397326325330823962251299568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS003G034082F01AtanPositive.hi) = N3.frac (1591456872093) 1099511627776 := root129_rup_cert (1591456872093 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082F01AtanValue.lo = N3.frac (795728436045) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G034082F01AtanValue.hi = N3.frac (1591456872093) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591456872090 : Int) * 549755813888 = (795728436045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082F01AtanPositive.lo) = q11EdgeS003G034082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591456872093 : Int) * 1099511627776 = (1591456872093 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082F01AtanPositive.hi) = q11EdgeS003G034082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082F01 : EV := ⟨⟨((1085334251275 : Rat) / 549755813888), ((542667125639 : Rat) / 274877906944)⟩, ⟨((2948731943187 : Rat) / 2199023255552), ((2948731943189 : Rat) / 2199023255552)⟩, ⟨((795728436045 : Rat) / 549755813888), ((1591456872093 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G034082F01AtU_exact : edge q11EdgeS003G034082F01U q11EdgeS003G034082Y = q11EdgeS003G034082F01 := by
  refine q11Edge082_exact q11EdgeS003G034082F01U q11EdgeS003G034082Y q11EdgeS003G034082F01LogArgument q11EdgeS003G034082F01AtanArgument q11EdgeS003G034082F01LogValue q11EdgeS003G034082F01AtanValue q11EdgeS003G034082F01
    q11EdgeS003G034082F01LogArgument_exact q11EdgeS003G034082F01AtanArgument_exact q11EdgeS003G034082F01LogValue_exact q11EdgeS003G034082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F01U = N3.frac (4960927252217125557829) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (4960927252217125557829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4960927252217125557829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082F01LogValue.lo = N3.frac (2948731943187) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082F01LogValue.hi = N3.frac (2948731943189) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2948731943187 : Int) * (2199023255552 : Int) = (2948731943187 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.lo) = N3.frac (2948731943187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2948731943189 : Int) * (2199023255552 : Int) = (2948731943189 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.hi) = N3.frac (2948731943189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082F01AtanValue.lo = N3.frac (795728436045) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G034082F01AtanValue.hi = N3.frac (1591456872093) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2948731943187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (749708687635 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.lo) - (1 : Rat)) = N3.frac (749708687635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4960927252217125557829 : Int) * (749708687635 : Int) * (575146811053020781470539579392000 : Int) = (743850051942481569206399377948883 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.lo) - (1 : Rat))) = N3.frac (743850051942481569206399377948883) (575146811053020781470539579392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (795728436045 : Int) * (2246667230675862427619295232 : Int) = (1529732023409349348097265625 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.lo) = N3.frac (1529732023409349348097265625) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((743850051942481569206399377948883 : Int) * 2246667230675862427619295232 + (1529732023409349348097265625 : Int) * 575146811053020781470539579392000) * (575146811053020781470539579392000 : Int) = (1135461449935275002319299377948883 : Int) * 575146811053020781470539579392000 * 2246667230675862427619295232 := rfl
  have hBridge57 : ((q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.lo)) = N3.frac (1135461449935275002319299377948883) (575146811053020781470539579392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2948731943189 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (749708687637 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.hi) - (1 : Rat)) = N3.frac (749708687637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4960927252217125557829 : Int) * (749708687637 : Int) * (2875734055265103907352697896960000 : Int) = (3719250259722329700536431140860073 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.hi) - (1 : Rat))) = N3.frac (3719250259722329700536431140860073) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (1591456872093 : Int) * (4493334461351724855238590464 : Int) = (3059464046824465985463515625 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.hi) = N3.frac (3059464046824465985463515625) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3719250259722329700536431140860073 : Int) * 4493334461351724855238590464 + (3059464046824465985463515625 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (5677307249689987931233081140860073 : Int) * 2875734055265103907352697896960000 * 4493334461351724855238590464 := rfl
  have hBridge77 : ((q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.hi)) = N3.frac (5677307249689987931233081140860073) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (575146811053020781470539579392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2170668502550 : Int) * 575146811053020781470539579392000 ≤ (1135461449935275002319299377948883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362939273608098609101108001374208 rfl
  have hInt80 : (1135461449935275002319299377948883 : Int) * 1099511627776 < ((2170668502550 : Int)+1) * 575146811053020781470539579392000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212207537444922172369431578017791 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.lo))) = N3.frac (2170668502550) 1099511627776 := root129_rdn_cert (2170668502550 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2170668502556 : Int)-1) * 2875734055265103907352697896960000 < (5677307249689987931233081140860073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403589520119597813485122143387647 rfl
  have hInt84 : (5677307249689987931233081140860073 : Int) * 1099511627776 ≤ (2170668502556 : Int) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472144535145506093867575753572352 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.hi))) = N3.frac (2170668502556) 1099511627776 := root129_rup_cert (2170668502556 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082F01.g.lo = N3.frac (1085334251275) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2170668502550 : Int) * 549755813888 = (1085334251275 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.lo))) = q11EdgeS003G034082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082F01.g.hi = N3.frac (542667125639) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2170668502556 : Int) * 274877906944 = (542667125639 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F01AtanValue.hi))) = q11EdgeS003G034082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082F01.l.lo = N3.frac (2948731943187) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2948731943187 : Int) * 2199023255552 = (2948731943187 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.lo) = q11EdgeS003G034082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082F01.l.hi = N3.frac (2948731943189) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2948731943189 : Int) * 2199023255552 = (2948731943189 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F01LogValue.hi) = q11EdgeS003G034082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082F01.a.lo = N3.frac (795728436045) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (795728436045 : Int) * 549755813888 = (795728436045 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G034082F01AtanValue.lo = q11EdgeS003G034082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082F01.a.hi = N3.frac (1591456872093) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1591456872093 : Int) * 1099511627776 = (1591456872093 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G034082F01AtanValue.hi = q11EdgeS003G034082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082F01_exact : edge (q11EdgeS003G034082X + frequencyEdge 1) q11EdgeS003G034082Y = q11EdgeS003G034082F01 := by
  rw [q11EdgeS003G034082F01U_exact]
  exact q11EdgeS003G034082F01AtU_exact

end Li2Lean.P0.Q11Data
end
