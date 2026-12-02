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
def q11EdgeS003G034082E2U : Rat := ((383863700016844440329 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082E2LogArgument : Rat := ((525794723795441298479147049769997241628241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082E2AtanArgument : Rat := ((383863700016844440329 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082E2U_exact : q11EdgeS003G034082X - 2 = q11EdgeS003G034082E2U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 1 - (2 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (383863700016844440329 : Int) * 1307732443485794605000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082X - (2 : Rat)) = N3.frac (383863700016844440329) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082E2U = N3.frac (383863700016844440329) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (383863700016844440329 : Int) * 1307732443485794605000 = (383863700016844440329 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X - (2 : Rat)) = q11EdgeS003G034082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082E2LogArgument_exact : q11EdgeS003G034082E2U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082E2LogArgument := by
  have hBridge1 : q11EdgeS003G034082E2U = N3.frac (383863700016844440329) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (383863700016844440329 : Int) * (383863700016844440329 : Int) * (1710164143745326980421736428247106025000000 : Int) = (147351340190621938378522049769997241628241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082E2U * q11EdgeS003G034082E2U) = N3.frac (147351340190621938378522049769997241628241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2U ^ 2) = (q11EdgeS003G034082E2U * q11EdgeS003G034082E2U) := pow_two q11EdgeS003G034082E2U
  have hBridge8 : (q11EdgeS003G034082E2U ^ 2) = N3.frac (147351340190621938378522049769997241628241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((147351340190621938378522049769997241628241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (525794723795441298479147049769997241628241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082E2U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (525794723795441298479147049769997241628241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082E2LogArgument = N3.frac (525794723795441298479147049769997241628241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (525794723795441298479147049769997241628241 : Int) * 1710164143745326980421736428247106025000000 = (525794723795441298479147049769997241628241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082E2U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082E2AtanArgument_exact : q11EdgeS003G034082E2U / q11EdgeS003G034082Y = q11EdgeS003G034082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G034082E2U = N3.frac (383863700016844440329) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (383863700016844440329 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (383863700016844440329 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082E2U / q11EdgeS003G034082Y) = N3.frac (383863700016844440329) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082E2AtanArgument = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (383863700016844440329 : Int) * 615177522025000000000 = (383863700016844440329 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082E2U / q11EdgeS003G034082Y) = q11EdgeS003G034082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082E2LogK : Int := -2
def q11EdgeS003G034082E2LogDown : Rat := ((1352191635523 : Rat) / 1099511627776)
def q11EdgeS003G034082E2LogUp : Rat := ((338047908881 : Rat) / 274877906944)
def q11EdgeS003G034082E2LogY : Rat := ((252680007747 : Rat) / 2451703263299)
theorem q11EdgeS003G034082E2LogK_exact : logRed q11EdgeS003G034082E2LogArgument = q11EdgeS003G034082E2LogK := by
  have hBridge1 : q11EdgeS003G034082E2LogArgument = N3.frac (525794723795441298479147049769997241628241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (794075366645819594053568937300012716005361 : Int) * 525794723795441298479147049769997241628241 + (-244140680650639660260363398487381953428917 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082E2LogArgument.num = (525794723795441298479147049769997241628241 : Int) ∧ q11EdgeS003G034082E2LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (794075366645819594053568937300012716005361) (-244140680650639660260363398487381953428917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 525794723795441298479147049769997241628241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (525794723795441298479147049769997241628241 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 525794723795441298479147049769997241628241 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (525794723795441298479147049769997241628241 : Int) * 4 * (427541035936331745105434107061776506250000 : Int) = (525794723795441298479147049769997241628241 : Int) * 1710164143745326980421736428247106025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G034082E2LogArgument / pow2z (-2 : Int)) = N3.frac (525794723795441298479147049769997241628241) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (427541035936331745105434107061776506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427541035936331745105434107061776506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (525794723795441298479147049769997241628241 : Int) * 3 ≤ (4 : Int) * 427541035936331745105434107061776506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132779972359003084984295278937114300115277 rfl
  have hBridge43 : (q11EdgeS003G034082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (427541035936331745105434107061776506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427541035936331745105434107061776506249999 rfl
  have hInt46 : (2 : Int) * 427541035936331745105434107061776506250000 ≤ (525794723795441298479147049769997241628241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722302099513660405226572935186438712384723 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (138 : Int) - 140 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G034082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 525794723795441298479147049769997241628241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G034082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G034082E2LogDown_exact : rdn (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK) = q11EdgeS003G034082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G034082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G034082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G034082E2LogArgument = N3.frac (525794723795441298479147049769997241628241) (1710164143745326980421736428247106025000000) := rfl
  have hInt11 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (525794723795441298479147049769997241628241 : Int) * 4 * (427541035936331745105434107061776506250000 : Int) = (525794723795441298479147049769997241628241 : Int) * 1710164143745326980421736428247106025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK) = N3.frac (525794723795441298479147049769997241628241) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (427541035936331745105434107061776506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1352191635523 : Int) * 427541035936331745105434107061776506250000 ≤ (525794723795441298479147049769997241628241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411842827840350581907095565612919042872016 rfl
  have hInt19 : (525794723795441298479147049769997241628241 : Int) * 1099511627776 < ((1352191635523 : Int)+1) * 427541035936331745105434107061776506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15698208095981163198338541448857463377983 rfl
  have hBridge20 : (rdn (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK)) = N3.frac (1352191635523) 1099511627776 := root129_rdn_cert (1352191635523 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G034082E2LogDown = N3.frac (1352191635523) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1352191635523 : Int) * 1099511627776 = (1352191635523 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK)) = q11EdgeS003G034082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G034082E2LogUp_exact : rup (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK) = q11EdgeS003G034082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G034082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G034082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G034082E2LogArgument = N3.frac (525794723795441298479147049769997241628241) (1710164143745326980421736428247106025000000) := rfl
  have hInt18 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (525794723795441298479147049769997241628241 : Int) * 4 * (427541035936331745105434107061776506250000 : Int) = (525794723795441298479147049769997241628241 : Int) * 1710164143745326980421736428247106025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK) = N3.frac (525794723795441298479147049769997241628241) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (427541035936331745105434107061776506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1352191635524 : Int)-1) * 427541035936331745105434107061776506250000 < (525794723795441298479147049769997241628241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411842827840350581907095565612919042872015 rfl
  have hInt26 : (525794723795441298479147049769997241628241 : Int) * 1099511627776 ≤ (1352191635524 : Int) * 427541035936331745105434107061776506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15698208095981163198338541448857463377984 rfl
  have hBridge27 : (rup (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK)) = N3.frac (1352191635524) 1099511627776 := root129_rup_cert (1352191635524 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G034082E2LogUp = N3.frac (338047908881) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1352191635524 : Int) * 274877906944 = (338047908881 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G034082E2LogArgument / pow2z q11EdgeS003G034082E2LogK)) = q11EdgeS003G034082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G034082E2LogY_exact : logCoordinate q11EdgeS003G034082E2LogDown = q11EdgeS003G034082E2LogY := by
  have hBridge1 : q11EdgeS003G034082E2LogDown = N3.frac (1352191635523) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1352191635523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (252680007747 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082E2LogDown - (1 : Rat)) = N3.frac (252680007747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1352191635523 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2451703263299 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082E2LogDown + (1 : Rat)) = N3.frac (2451703263299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252680007747 : Int) * 1099511627776 * (2451703263299 : Int) = (252680007747 : Int) * 1099511627776 * (2451703263299 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082E2LogDown - (1 : Rat)) / (q11EdgeS003G034082E2LogDown + (1 : Rat))) = N3.frac (252680007747) (2451703263299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082E2LogDown = ((q11EdgeS003G034082E2LogDown - (1 : Rat)) / (q11EdgeS003G034082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082E2LogDown = N3.frac (252680007747) (2451703263299) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt23 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252680007747 : Int) * 2451703263299 = (252680007747 : Int) * 2451703263299 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082E2LogDown = q11EdgeS003G034082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082E2LogH0 : Rat := ((3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652 : Rat) / 3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385)
def q11EdgeS003G034082E2LogH1 : Rat := ((505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089 : Rat) / 1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155)
def q11EdgeS003G034082E2LogH2 : Rat := ((16850314906912031545404624232028923671208077896968927743386033374513652761952 : Rat) / 83611913040854067870537794955842164644588299562934839486294521051795851527385)
def q11EdgeS003G034082E2LogH3 : Rat := ((400745298657316162746485381190764119410735819601255 : Rat) / 2782033438314391636803439739211225189706681522083677)
def q11EdgeS003G034082E2LogH4 : Rat := ((66693962480815838744141492 : Rat) / 595074040235825606315976699)
def q11EdgeS003G034082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082E2LogP1 : Rat := ((63847186315023980016009 : Rat) / 6010848891270965720363401)
def q11EdgeS003G034082E2LogP2 : Rat := ((4076463200345385392324927186474837791896288081 : Rat) / 36130304393693397880564152457288638827359500286801)
def q11EdgeS003G034082E2LogP3 : Rat := ((260270705458790747147053378809704943058266928203046162713650055888729 : Rat) / 217173800106114462001396870015174453622307271592038544120245509225443770201)
def q11EdgeS003G034082E2LogP4 : Rat := ((16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561 : Rat) / 1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601)
def q11EdgeS003G034082E2LogP5 : Rat := ((1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049 : Rat) / 7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001)
def q11EdgeS003G034082E2LogP6 : Rat := ((67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441 : Rat) / 47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401)
theorem q11EdgeS003G034082E2LogH6_exact : hsum (q11EdgeS003G034082E2LogY ^ 2) 6 0 = q11EdgeS003G034082E2LogH6 := by
  have hBridge1 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt2 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge6 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge8 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082E2LogH5_exact : hsum (q11EdgeS003G034082E2LogY ^ 2) 5 1 = q11EdgeS003G034082E2LogH5 := by
  have hBridge1 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt2 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge6 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge8 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63847186315023980016009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6010848891270965720363401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH6)) = q11EdgeS003G034082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 5 0 q11EdgeS003G034082E2LogH6 q11EdgeS003G034082E2LogH5 q11EdgeS003G034082E2LogH6_exact hBridge32
theorem q11EdgeS003G034082E2LogH4_exact : hsum (q11EdgeS003G034082E2LogY ^ 2) 4 2 = q11EdgeS003G034082E2LogH4 := by
  have hBridge1 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt2 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge6 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge8 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E2LogH4 = N3.frac (66693962480815838744141492) (595074040235825606315976699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66119337803980622923997411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63847186315023980016009 : Int) * (1 : Int) * (66119337803980622923997411 : Int) = (63847186315023980016009 : Int) * 6010848891270965720363401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH5) = N3.frac (63847186315023980016009) (66119337803980622923997411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66119337803980622923997411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (595074040235825606315976699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66119337803980622923997411 + (63847186315023980016009 : Int) * 9) * (595074040235825606315976699 : Int) = (66693962480815838744141492 : Int) * 9 * 66119337803980622923997411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH5)) = N3.frac (66693962480815838744141492) (595074040235825606315976699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (595074040235825606315976699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595074040235825606315976699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66693962480815838744141492 : Int) * 595074040235825606315976699 = (66693962480815838744141492 : Int) * 595074040235825606315976699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH5)) = q11EdgeS003G034082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 4 1 q11EdgeS003G034082E2LogH5 q11EdgeS003G034082E2LogH4 q11EdgeS003G034082E2LogH5_exact hBridge32
theorem q11EdgeS003G034082E2LogH3_exact : hsum (q11EdgeS003G034082E2LogY ^ 2) 3 3 = q11EdgeS003G034082E2LogH3 := by
  have hBridge1 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt2 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge6 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge8 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E2LogH3 = N3.frac (400745298657316162746485381190764119410735819601255) (2782033438314391636803439739211225189706681522083677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E2LogH4 = N3.frac (66693962480815838744141492) (595074040235825606315976699) := rfl
  have hInt19 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (595074040235825606315976699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397433348330627376686205677030175027100954503154811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63847186315023980016009 : Int) * (66693962480815838744141492 : Int) * (397433348330627376686205677030175027100954503154811 : Int) = (473135760955540865754243451512727472825902349492 : Int) * 6010848891270965720363401 * 595074040235825606315976699 := rfl
  have hBridge23 : ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH4) = N3.frac (473135760955540865754243451512727472825902349492) (397433348330627376686205677030175027100954503154811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397433348330627376686205677030175027100954503154811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2782033438314391636803439739211225189706681522083677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 397433348330627376686205677030175027100954503154811 + (473135760955540865754243451512727472825902349492 : Int) * 7) * (2782033438314391636803439739211225189706681522083677 : Int) = (400745298657316162746485381190764119410735819601255 : Int) * 7 * 397433348330627376686205677030175027100954503154811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH4)) = N3.frac (400745298657316162746485381190764119410735819601255) (2782033438314391636803439739211225189706681522083677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2782033438314391636803439739211225189706681522083677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2782033438314391636803439739211225189706681522083677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (400745298657316162746485381190764119410735819601255 : Int) * 2782033438314391636803439739211225189706681522083677 = (400745298657316162746485381190764119410735819601255 : Int) * 2782033438314391636803439739211225189706681522083677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH4)) = q11EdgeS003G034082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 3 2 q11EdgeS003G034082E2LogH4 q11EdgeS003G034082E2LogH3 q11EdgeS003G034082E2LogH4_exact hBridge32
theorem q11EdgeS003G034082E2LogH2_exact : hsum (q11EdgeS003G034082E2LogY ^ 2) 2 4 = q11EdgeS003G034082E2LogH2 := by
  have hBridge1 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt2 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge6 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge8 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E2LogH2 = N3.frac (16850314906912031545404624232028923671208077896968927743386033374513652761952) (83611913040854067870537794955842164644588299562934839486294521051795851527385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E2LogH3 = N3.frac (400745298657316162746485381190764119410735819601255) (2782033438314391636803439739211225189706681522083677) := rfl
  have hInt19 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2782033438314391636803439739211225189706681522083677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16722382608170813574107558991168432928917659912586967897258904210359170305477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63847186315023980016009 : Int) * (400745298657316162746485381190764119410735819601255 : Int) * (16722382608170813574107558991168432928917659912586967897258904210359170305477 : Int) = (25586459748243594259413048172098148458083596876391969225425832830896491295 : Int) * 6010848891270965720363401 * 2782033438314391636803439739211225189706681522083677 := rfl
  have hBridge23 : ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH3) = N3.frac (25586459748243594259413048172098148458083596876391969225425832830896491295) (16722382608170813574107558991168432928917659912586967897258904210359170305477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16722382608170813574107558991168432928917659912586967897258904210359170305477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83611913040854067870537794955842164644588299562934839486294521051795851527385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16722382608170813574107558991168432928917659912586967897258904210359170305477 + (25586459748243594259413048172098148458083596876391969225425832830896491295 : Int) * 5) * (83611913040854067870537794955842164644588299562934839486294521051795851527385 : Int) = (16850314906912031545404624232028923671208077896968927743386033374513652761952 : Int) * 5 * 16722382608170813574107558991168432928917659912586967897258904210359170305477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH3)) = N3.frac (16850314906912031545404624232028923671208077896968927743386033374513652761952) (83611913040854067870537794955842164644588299562934839486294521051795851527385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83611913040854067870537794955842164644588299562934839486294521051795851527385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83611913040854067870537794955842164644588299562934839486294521051795851527385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16850314906912031545404624232028923671208077896968927743386033374513652761952 : Int) * 83611913040854067870537794955842164644588299562934839486294521051795851527385 = (16850314906912031545404624232028923671208077896968927743386033374513652761952 : Int) * 83611913040854067870537794955842164644588299562934839486294521051795851527385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH3)) = q11EdgeS003G034082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 2 3 q11EdgeS003G034082E2LogH3 q11EdgeS003G034082E2LogH2 q11EdgeS003G034082E2LogH3_exact hBridge32
theorem q11EdgeS003G034082E2LogH1_exact : hsum (q11EdgeS003G034082E2LogY ^ 2) 1 5 = q11EdgeS003G034082E2LogH1 := by
  have hBridge1 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt2 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge6 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge8 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E2LogH1 = N3.frac (505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089) (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E2LogH2 = N3.frac (16850314906912031545404624232028923671208077896968927743386033374513652761952) (83611913040854067870537794955842164644588299562934839486294521051795851527385) := rfl
  have hInt19 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83611913040854067870537794955842164644588299562934839486294521051795851527385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (502578574798662073800537901110337818840606435153470075800110788307521556344796718826909640483103236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63847186315023980016009 : Int) * (16850314906912031545404624232028923671208077896968927743386033374513652761952 : Int) * (502578574798662073800537901110337818840606435153470075800110788307521556344796718826909640483103236385 : Int) = (1075845195328438430215830867266127996004002633540995112158080015771243321727751532772700676026089568 : Int) * 6010848891270965720363401 * 83611913040854067870537794955842164644588299562934839486294521051795851527385 := rfl
  have hBridge23 : ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH2) = N3.frac (1075845195328438430215830867266127996004002633540995112158080015771243321727751532772700676026089568) (502578574798662073800537901110337818840606435153470075800110788307521556344796718826909640483103236385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (502578574798662073800537901110337818840606435153470075800110788307521556344796718826909640483103236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 502578574798662073800537901110337818840606435153470075800110788307521556344796718826909640483103236385 + (1075845195328438430215830867266127996004002633540995112158080015771243321727751532772700676026089568 : Int) * 3) * (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 : Int) = (505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089 : Int) * 3 * 502578574798662073800537901110337818840606435153470075800110788307521556344796718826909640483103236385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH2)) = N3.frac (505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089) (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089 : Int) * 1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 = (505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089 : Int) * 1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH2)) = q11EdgeS003G034082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 1 4 q11EdgeS003G034082E2LogH2 q11EdgeS003G034082E2LogH1 q11EdgeS003G034082E2LogH2_exact hBridge32
theorem q11EdgeS003G034082E2LogH0_exact : hsum (q11EdgeS003G034082E2LogY ^ 2) 0 6 = q11EdgeS003G034082E2LogH0 := by
  have hBridge1 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt2 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge6 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge8 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E2LogH0 = N3.frac (3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652) (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E2LogH1 = N3.frac (505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089) (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155) := rfl
  have hInt19 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63847186315023980016009 : Int) * (505806110384647389091185393712136202828618443054093061136585028354835286309979973425227742511181505089 : Int) * (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) = (10764765656335389135169228740694538765452478580600438679694673258223252526961732958765845271905819294009797573129512978323267 : Int) * 6010848891270965720363401 * 1507735724395986221401613703331013456521819305460410227400332364922564669034390156480728921449309709155 := rfl
  have hBridge23 : ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH1) = N3.frac (10764765656335389135169228740694538765452478580600438679694673258223252526961732958765845271905819294009797573129512978323267) (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 + (10764765656335389135169228740694538765452478580600438679694673258223252526961732958765845271905819294009797573129512978323267 : Int) * 1) * (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) = (3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652 : Int) * 1 * 3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH1)) = N3.frac (3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652) (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652 : Int) * 3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 = (3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652 : Int) * 3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082E2LogY ^ 2) * q11EdgeS003G034082E2LogH1)) = q11EdgeS003G034082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 0 5 q11EdgeS003G034082E2LogH1 q11EdgeS003G034082E2LogH0 q11EdgeS003G034082E2LogH1_exact hBridge32
theorem q11EdgeS003G034082E2LogP0_exact : (q11EdgeS003G034082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082E2LogP0 := by
  have hBridge1 : q11EdgeS003G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082E2LogP1_exact : (q11EdgeS003G034082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082E2LogP1 := by
  have hBridge1 : q11EdgeS003G034082E2LogP1 = N3.frac (63847186315023980016009) (6010848891270965720363401) := rfl
  have hBridge2 : q11EdgeS003G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt4 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge8 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge10 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (63847186315023980016009 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 1 * 6010848891270965720363401 := rfl
  have hBridge15 : (q11EdgeS003G034082E2LogP0 * (q11EdgeS003G034082E2LogY ^ 2)) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63847186315023980016009 : Int) * 6010848891270965720363401 = (63847186315023980016009 : Int) * 6010848891270965720363401 := rfl
  have hBridge19 : (q11EdgeS003G034082E2LogP0 * (q11EdgeS003G034082E2LogY ^ 2)) = q11EdgeS003G034082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 0 q11EdgeS003G034082E2LogP0 q11EdgeS003G034082E2LogP1 q11EdgeS003G034082E2LogP0_exact hBridge19
theorem q11EdgeS003G034082E2LogP2_exact : (q11EdgeS003G034082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082E2LogP2 := by
  have hBridge1 : q11EdgeS003G034082E2LogP2 = N3.frac (4076463200345385392324927186474837791896288081) (36130304393693397880564152457288638827359500286801) := rfl
  have hBridge2 : q11EdgeS003G034082E2LogP1 = N3.frac (63847186315023980016009) (6010848891270965720363401) := rfl
  have hBridge3 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt4 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge8 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge10 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge9.trans hBridge8
  have hInt11 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36130304393693397880564152457288638827359500286801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63847186315023980016009 : Int) * (63847186315023980016009 : Int) * (36130304393693397880564152457288638827359500286801 : Int) = (4076463200345385392324927186474837791896288081 : Int) * 6010848891270965720363401 * 6010848891270965720363401 := rfl
  have hBridge15 : (q11EdgeS003G034082E2LogP1 * (q11EdgeS003G034082E2LogY ^ 2)) = N3.frac (4076463200345385392324927186474837791896288081) (36130304393693397880564152457288638827359500286801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36130304393693397880564152457288638827359500286801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36130304393693397880564152457288638827359500286801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4076463200345385392324927186474837791896288081 : Int) * 36130304393693397880564152457288638827359500286801 = (4076463200345385392324927186474837791896288081 : Int) * 36130304393693397880564152457288638827359500286801 := rfl
  have hBridge19 : (q11EdgeS003G034082E2LogP1 * (q11EdgeS003G034082E2LogY ^ 2)) = q11EdgeS003G034082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 1 q11EdgeS003G034082E2LogP1 q11EdgeS003G034082E2LogP2 q11EdgeS003G034082E2LogP1_exact hBridge19
theorem q11EdgeS003G034082E2LogP3_exact : (q11EdgeS003G034082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082E2LogP3 := by
  have hBridge1 : q11EdgeS003G034082E2LogP3 = N3.frac (260270705458790747147053378809704943058266928203046162713650055888729) (217173800106114462001396870015174453622307271592038544120245509225443770201) := rfl
  have hBridge2 : q11EdgeS003G034082E2LogP2 = N3.frac (4076463200345385392324927186474837791896288081) (36130304393693397880564152457288638827359500286801) := rfl
  have hBridge3 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt4 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge8 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge10 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge9.trans hBridge8
  have hInt11 : (36130304393693397880564152457288638827359500286801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217173800106114462001396870015174453622307271592038544120245509225443770201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4076463200345385392324927186474837791896288081 : Int) * (63847186315023980016009 : Int) * (217173800106114462001396870015174453622307271592038544120245509225443770201 : Int) = (260270705458790747147053378809704943058266928203046162713650055888729 : Int) * 36130304393693397880564152457288638827359500286801 * 6010848891270965720363401 := rfl
  have hBridge15 : (q11EdgeS003G034082E2LogP2 * (q11EdgeS003G034082E2LogY ^ 2)) = N3.frac (260270705458790747147053378809704943058266928203046162713650055888729) (217173800106114462001396870015174453622307271592038544120245509225443770201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217173800106114462001396870015174453622307271592038544120245509225443770201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217173800106114462001396870015174453622307271592038544120245509225443770201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260270705458790747147053378809704943058266928203046162713650055888729 : Int) * 217173800106114462001396870015174453622307271592038544120245509225443770201 = (260270705458790747147053378809704943058266928203046162713650055888729 : Int) * 217173800106114462001396870015174453622307271592038544120245509225443770201 := rfl
  have hBridge19 : (q11EdgeS003G034082E2LogP2 * (q11EdgeS003G034082E2LogY ^ 2)) = q11EdgeS003G034082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 2 q11EdgeS003G034082E2LogP2 q11EdgeS003G034082E2LogP3 q11EdgeS003G034082E2LogP2_exact hBridge19
theorem q11EdgeS003G034082E2LogP4_exact : (q11EdgeS003G034082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082E2LogP4 := by
  have hBridge1 : q11EdgeS003G034082E2LogP4 = N3.frac (16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561) (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601) := rfl
  have hBridge2 : q11EdgeS003G034082E2LogP3 = N3.frac (260270705458790747147053378809704943058266928203046162713650055888729) (217173800106114462001396870015174453622307271592038544120245509225443770201) := rfl
  have hBridge3 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt4 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge8 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge10 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge9.trans hBridge8
  have hInt11 : (217173800106114462001396870015174453622307271592038544120245509225443770201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (260270705458790747147053378809704943058266928203046162713650055888729 : Int) * (63847186315023980016009 : Int) * (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 : Int) = (16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561 : Int) * 217173800106114462001396870015174453622307271592038544120245509225443770201 * 6010848891270965720363401 := rfl
  have hBridge15 : (q11EdgeS003G034082E2LogP3 * (q11EdgeS003G034082E2LogY ^ 2)) = N3.frac (16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561) (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561 : Int) * 1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 = (16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561 : Int) * 1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 := rfl
  have hBridge19 : (q11EdgeS003G034082E2LogP3 * (q11EdgeS003G034082E2LogY ^ 2)) = q11EdgeS003G034082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 3 q11EdgeS003G034082E2LogP3 q11EdgeS003G034082E2LogP4 q11EdgeS003G034082E2LogP3_exact hBridge19
theorem q11EdgeS003G034082E2LogP5_exact : (q11EdgeS003G034082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082E2LogP5 := by
  have hBridge1 : q11EdgeS003G034082E2LogP5 = N3.frac (1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049) (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001) := rfl
  have hBridge2 : q11EdgeS003G034082E2LogP4 = N3.frac (16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561) (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601) := rfl
  have hBridge3 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt4 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge8 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge10 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge9.trans hBridge8
  have hInt11 : (1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16617552223770141683379547305919871840718668731881720175682325412622282718766670466142662561 : Int) * (63847186315023980016009 : Int) * (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 : Int) = (1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049 : Int) * 1305398895580940451429968574312565763222354377022000196883404644954601445051420048901064001254813601 * 6010848891270965720363401 := rfl
  have hBridge15 : (q11EdgeS003G034082E2LogP4 * (q11EdgeS003G034082E2LogY ^ 2)) = N3.frac (1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049) (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049 : Int) * 7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 = (1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049 : Int) * 7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 := rfl
  have hBridge19 : (q11EdgeS003G034082E2LogP4 * (q11EdgeS003G034082E2LogY ^ 2)) = q11EdgeS003G034082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 4 q11EdgeS003G034082E2LogP4 q11EdgeS003G034082E2LogP5 q11EdgeS003G034082E2LogP4_exact hBridge19
theorem q11EdgeS003G034082E2LogP6_exact : (q11EdgeS003G034082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082E2LogP6 := by
  have hBridge1 : q11EdgeS003G034082E2LogP6 = N3.frac (67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441) (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401) := rfl
  have hBridge2 : q11EdgeS003G034082E2LogP5 = N3.frac (1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049) (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001) := rfl
  have hBridge3 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hInt4 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge8 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge10 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge9.trans hBridge8
  have hInt11 : (7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1060983952930693296961038097249325999628905977370428630573739654250661457921593386134284624704855781255690664939049 : Int) * (63847186315023980016009 : Int) * (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 : Int) = (67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441 : Int) * 7846555504169039065317543580823392810535737290484341250824079008582440230553419718164671910968562055039353520980758237417001 * 6010848891270965720363401 := rfl
  have hBridge15 : (q11EdgeS003G034082E2LogP5 * (q11EdgeS003G034082E2LogY ^ 2)) = N3.frac (67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441) (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441 : Int) * 47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 = (67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441 : Int) * 47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 := rfl
  have hBridge19 : (q11EdgeS003G034082E2LogP5 * (q11EdgeS003G034082E2LogY ^ 2)) = q11EdgeS003G034082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2LogY ^ 2) 5 q11EdgeS003G034082E2LogP5 q11EdgeS003G034082E2LogP6 q11EdgeS003G034082E2LogP5_exact hBridge19
def q11EdgeS003G034082E2LogPositive : QI := ⟨((-324200282713 : Rat) / 274877906944), ((-1296801130849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082E2LogPositive_exact : logPos q11EdgeS003G034082E2LogArgument q11EdgeS003G034082E2LogK = q11EdgeS003G034082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082E2LogArgument q11EdgeS003G034082E2LogK q11EdgeS003G034082E2LogDown q11EdgeS003G034082E2LogUp q11EdgeS003G034082E2LogY q11EdgeS003G034082E2LogH0 q11EdgeS003G034082E2LogP6 q11EdgeS003G034082E2LogPositive
    q11EdgeS003G034082E2LogDown_exact q11EdgeS003G034082E2LogUp_exact q11EdgeS003G034082E2LogY_exact q11EdgeS003G034082E2LogH0_exact q11EdgeS003G034082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E2LogDown = N3.frac (1352191635523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082E2LogUp = N3.frac (338047908881) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G034082E2LogY = N3.frac (252680007747) (2451703263299) := rfl
  have hBridge7 : q11EdgeS003G034082E2LogH0 = N3.frac (3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652) (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385) := rfl
  have hBridge8 : q11EdgeS003G034082E2LogP6 = N3.frac (67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441) (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1352191635523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352191635522 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2451703263299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2451703263298 rfl
  have hInt15 : (0 : Int) * 2451703263299 ≤ (252680007747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252680007747 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G034082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (252680007747 : Int) * (3031688634761415429282423507357700770821711335417071820246965091562462741290028324452164530994802210484160903150721434383868652 : Int) * (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 : Int) = (766047107718006304167768102490078742271337891788983423016058530789241649803563213796422363222685244161870501628918808748754883159190447044 : Int) * 2451703263299 * 3020923869105080040147254278617006232056258856836471381567270418304239488763066591493398685722896391190151105577591921405545385 := rfl
  have hBridge21 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0) = N3.frac (766047107718006304167768102490078742271337891788983423016058530789241649803563213796422363222685244161870501628918808748754883159190447044) (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (766047107718006304167768102490078742271337891788983423016058530789241649803563213796422363222685244161870501628918808748754883159190447044 : Int) * (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 : Int) = (1532094215436012608335536204980157484542675783577966846032117061578483299607126427592844726445370488323741003257837617497509766318380894088 : Int) * 1 * 7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) = N3.frac (1532094215436012608335536204980157484542675783577966846032117061578483299607126427592844726445370488323741003257837617497509766318380894088) (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (115633259151502545610574404190890721559520414477182874214389699999983247495900005702502836786384006808247765001940886311989804341119138819835419628408557927002899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (252680007747 : Int) * (67740840120016607625369592818619400791101678533122491641048359721530014039673434572847207132037067614961151536904247286182025250029235441 : Int) * (115633259151502545610574404190890721559520414477182874214389699999983247495900005702502836786384006808247765001940886311989804341119138819835419628408557927002899 : Int) = (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427 : Int) * 2451703263299 * 47164459452530561906858206184448887732450759088939588871769904287688687598683955461414391446042262646318111324670440358227537536221448140441295580401 := rfl
  have hBridge31 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) = N3.frac (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427) (115633259151502545610574404190890721559520414477182874214389699999983247495900005702502836786384006808247765001940886311989804341119138819835419628408557927002899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2451703263299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (252680007747 : Int) * (252680007747 : Int) * (6010848891270965720363401 : Int) = (63847186315023980016009 : Int) * 2451703263299 * 2451703263299 := rfl
  have hBridge36 : (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) = N3.frac (63847186315023980016009) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G034082E2LogY ^ 2) = (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogY) := pow_two q11EdgeS003G034082E2LogY
  have hBridge38 : (q11EdgeS003G034082E2LogY ^ 2) = N3.frac (63847186315023980016009) (6010848891270965720363401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6010848891270965720363401 - (63847186315023980016009 : Int) * 1) * (6010848891270965720363401 : Int) = (5947001704955941740347392 : Int) * 1 * 6010848891270965720363401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2)) = N3.frac (5947001704955941740347392) (6010848891270965720363401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (115633259151502545610574404190890721559520414477182874214389699999983247495900005702502836786384006808247765001940886311989804341119138819835419628408557927002899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6010848891270965720363401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (114405003646364008666531872835607957578156022434188143012887144400042973731210789408069803920178769822503731822063510412867388489540764550263419218918709508702208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5947001704955941740347392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427 : Int) * 6010848891270965720363401 * (114405003646364008666531872835607957578156022434188143012887144400042973731210789408069803920178769822503731822063510412867388489540764550263419218918709508702208 : Int) = (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427 : Int) * 115633259151502545610574404190890721559520414477182874214389699999983247495900005702502836786384006808247765001940886311989804341119138819835419628408557927002899 * (5947001704955941740347392 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))) = N3.frac (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427) (114405003646364008666531872835607957578156022434188143012887144400042973731210789408069803920178769822503731822063510412867388489540764550263419218918709508702208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (114405003646364008666531872835607957578156022434188143012887144400042973731210789408069803920178769822503731822063510412867388489540764550263419218918709508702208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427 : Int) * (57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 : Int) = (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427 : Int) * 1 * 114405003646364008666531872835607957578156022434188143012887144400042973731210789408069803920178769822503731822063510412867388489540764550263419218918709508702208 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2)))) = N3.frac (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427) (57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G034082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G034082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G034082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G034082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((338047908881 : Int) * 1099511627776 - (1352191635523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G034082E2LogUp - q11EdgeS003G034082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1352191635523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1352191635523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1352191635523 : Int) = (1 : Int) * 1099511627776 * (1352191635523 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G034082E2LogUp - q11EdgeS003G034082E2LogDown) / q11EdgeS003G034082E2LogDown) = N3.frac (1) (1352191635523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1532094215436012608335536204980157484542675783577966846032117061578483299607126427592844726445370488323741003257837617497509766318380894088 : Int) * 57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 - (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427 : Int) * 7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115) * (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) = (4555683455668961496646065297309373447735085185596229828970810614609017509125576967857223699842030915102893803035310107193569528310053994502232060608121483059359853 : Int) * 7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 * 57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) = N3.frac (4555683455668961496646065297309373447735085185596229828970810614609017509125576967857223699842030915102893803035310107193569528310053994502232060608121483059359853) (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G034082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4555683455668961496646065297309373447735085185596229828970810614609017509125576967857223699842030915102893803035310107193569528310053994502232060608121483059359853 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040) * (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 : Int) = (-2477133392935811652043397763607152491904681789888681232089466701625573852811448199614397957691286856728982692831417481221403534249770266054234342074148435564004831975172834352419 : Int) * 22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) + ((q11EdgeS003G034082E2LogK : Rat) * L2.hi)) = N3.frac (-2477133392935811652043397763607152491904681789888681232089466701625573852811448199614397957691286856728982692831417481221403534249770266054234342074148435564004831975172834352419) (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1532094215436012608335536204980157484542675783577966846032117061578483299607126427592844726445370488323741003257837617497509766318380894088 : Int) * 57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 + (17116756006314084824547047987146985757740070060414094783960042277637846710237702213217129933970439896839546583449006160669677866229536823208366961427 : Int) * 7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115) * (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) = (4555683455682141398770927142624274674685188364629689682917329467592666741679358109824106730546208105152051041755876558062825263053769646459228803961991925619658643 : Int) * 7406408908062765861167613247380054335730149902263448141788699881648492736406829803390810511603262803122963939973494793960115151199349325115 * 57202501823182004333265936417803978789078011217094071506443572200021486865605394704034901960089384911251865911031755206433694244770382275131709609459354754351104 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) = N3.frac (4555683455682141398770927142624274674685188364629689682917329467592666741679358109824106730546208105152051041755876558062825263053769646459228803961991925619658643) (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1352191635523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4555683455682141398770927142624274674685188364629689682917329467592666741679358109824106730546208105152051041755876558062825263053769646459228803961991925619658643 : Int) * 1352191635523 + (1 : Int) * 22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040) * (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) = (4555683455698428264199884659469853004424387694449677649950365809938996053389586255421833902415188145371836791396225443458677278284174742345459997832250406996447123 : Int) * 22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 * 1352191635523 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) + ((q11EdgeS003G034082E2LogUp - q11EdgeS003G034082E2LogDown) / q11EdgeS003G034082E2LogDown)) = N3.frac (4555683455698428264199884659469853004424387694449677649950365809938996053389586255421833902415188145371836791396225443458677278284174742345459997832250406996447123) (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G034082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4555683455698428264199884659469853004424387694449677649950365809938996053389586255421833902415188145371836791396225443458677278284174742345459997832250406996447123 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040) * (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 : Int) = (-2477133392933001482098838161960316239689685711407468913225870237090133314469547294180874136102801769888252992469194412731683028847623430788866654677850778714244901707907161367261 : Int) * 22022963201925071668307385520854531833795034318581217529980775297008272443258076961053437254634413190831968375747225754476972284236597175925708199641851580425175040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) + ((q11EdgeS003G034082E2LogUp - q11EdgeS003G034082E2LogDown) / q11EdgeS003G034082E2LogDown)) + ((q11EdgeS003G034082E2LogK : Rat) * L2.lo)) = N3.frac (-2477133392933001482098838161960316239689685711407468913225870237090133314469547294180874136102801769888252992469194412731683028847623430788866654677850778714244901707907161367261) (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1296801130852 : Int) * 2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 ≤ (-2477133392935811652043397763607152491904681789888681232089466701625573852811448199614397957691286856728982692831417481221403534249770266054234342074148435564004831975172834352419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1355860039616101438974305545031057347046117587311713581543452359175736500620029209656479959189996408952847755425224331094657037326126519343333011155087321256343682236174466809856 rfl
  have hInt114 : (-2477133392935811652043397763607152491904681789888681232089466701625573852811448199614397957691286856728982692831417481221403534249770266054234342074148435564004831975172834352419 : Int) * 1099511627776 < ((-1296801130852 : Int)+1) * 2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744413398067487701756302967928855127948068272233156559484072140432138602687511394081678958679038662499480771619761035199915057041529919095626892527797999447656317763825533190143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) + ((q11EdgeS003G034082E2LogK : Rat) * L2.hi))) = N3.frac (-1296801130852) 1099511627776 := root129_rdn_cert (-1296801130852 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1296801130849 : Int)-1) * 2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 < (-2477133392933001482098838161960316239689685711407468913225870237090133314469547294180874136102801769888252992469194412731683028847623430788866654677850778714244901707907161367261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245127694318842439676146472548856165392148415798472530449285313521190853306968036607609973603356366944813554485380416505381176182160530721369082483533882829874514795356135358463 rfl
  have hInt118 : (-2477133392933001482098838161960316239689685711407468913225870237090133314469547294180874136102801769888252992469194412731683028847623430788866654677850778714244901707907161367261 : Int) * 1099511627776 ≤ (-1296801130849 : Int) * 2100273437683589140730608512959912474994185859544870141027524499607875103307540603738158917869035071452328527044985366294572094367656438438959903682885320704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855145743364746701054462040411056309602037443746397610578239186086684250000572567130548944265678704507514972559604949789190918185495907717590821199351437874125485204643864641536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) + ((q11EdgeS003G034082E2LogUp - q11EdgeS003G034082E2LogDown) / q11EdgeS003G034082E2LogDown)) + ((q11EdgeS003G034082E2LogK : Rat) * L2.lo))) = N3.frac (-1296801130849) 1099511627776 := root129_rup_cert (-1296801130849 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G034082E2LogPositive.lo = N3.frac (-324200282713) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G034082E2LogPositive.hi = N3.frac (-1296801130849) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1296801130852 : Int) * 274877906944 = (-324200282713 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) + ((q11EdgeS003G034082E2LogK : Rat) * L2.hi))) = q11EdgeS003G034082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1296801130849 : Int) * 1099511627776 = (-1296801130849 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082E2LogY * q11EdgeS003G034082E2LogP6) / ((1 : Rat) - (q11EdgeS003G034082E2LogY ^ 2))))) + ((q11EdgeS003G034082E2LogUp - q11EdgeS003G034082E2LogDown) / q11EdgeS003G034082E2LogDown)) + ((q11EdgeS003G034082E2LogK : Rat) * L2.lo))) = q11EdgeS003G034082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G034082E2LogValue : QI := ⟨((-324200282713 : Rat) / 274877906944), ((-1296801130849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082E2LogValue_exact : logI q11EdgeS003G034082E2LogArgument = q11EdgeS003G034082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082E2LogArgument q11EdgeS003G034082E2LogK q11EdgeS003G034082E2LogPositive q11EdgeS003G034082E2LogValue q11EdgeS003G034082E2LogK_exact q11EdgeS003G034082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E2LogArgument = N3.frac (525794723795441298479147049769997241628241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (525794723795441298479147049769997241628241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525794723795441298479147049769997241628240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082E2LogPositive.lo = N3.frac (-324200282713) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G034082E2LogPositive.hi = N3.frac (-1296801130849) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082E2LogValue.lo = N3.frac (-324200282713) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G034082E2LogValue.hi = N3.frac (-1296801130849) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-324200282713 : Int) * 274877906944 = (-324200282713 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G034082E2LogPositive.lo = q11EdgeS003G034082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1296801130849 : Int) * 1099511627776 = (-1296801130849 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082E2LogPositive.hi = q11EdgeS003G034082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082E2AtanMagnitude : Rat := ((383863700016844440329 : Rat) / 615177522025000000000)
def q11EdgeS003G034082E2AtanReduced : Rat := ((383863700016844440329 : Rat) / 615177522025000000000)
def q11EdgeS003G034082E2AtanRatio : Rat := ((152549878008688880658 : Rat) / 1614218744066844440329)
def q11EdgeS003G034082E2AtanDown : Rat := ((51954038231 : Rat) / 549755813888)
def q11EdgeS003G034082E2AtanUp : Rat := ((103908076463 : Rat) / 1099511627776)
def q11EdgeS003G034082E2AtanIndex : Nat := 2
theorem q11EdgeS003G034082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082E2AtanArgument = q11EdgeS003G034082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082E2AtanArgument = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (383863700016844440329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383863700016844440329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082E2AtanMagnitude = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383863700016844440329 : Int) * 615177522025000000000 = (383863700016844440329 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082E2AtanArgument = q11EdgeS003G034082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082E2AtanMagnitude = q11EdgeS003G034082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G034082E2AtanMagnitude = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (383863700016844440329 : Int) * 1 ≤ (1 : Int) * 615177522025000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231313822008155559671 rfl
  have hBridge6 : q11EdgeS003G034082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082E2AtanReduced = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383863700016844440329 : Int) * 615177522025000000000 = (383863700016844440329 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082E2AtanMagnitude = q11EdgeS003G034082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082E2AtanIndex_exact : atIdx q11EdgeS003G034082E2AtanReduced = q11EdgeS003G034082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G034082E2AtanReduced = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt12 : (1 : Int) * 615177522025000000000 ≤ (383863700016844440329 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2455732078109755522632 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt24 : (3 : Int) * 615177522025000000000 ≤ (383863700016844440329 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1225377034059755522632 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (383863700016844440329 : Int) * 8 < (5 : Int) * 615177522025000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4978009990244477367 rfl
  have hBridge37 : q11EdgeS003G034082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G034082E2AtanIndex]
theorem q11EdgeS003G034082E2AtanRatio_exact : (q11EdgeS003G034082E2AtanReduced - (q11EdgeS003G034082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082E2AtanReduced * ((q11EdgeS003G034082E2AtanIndex : Rat) / 4)) = q11EdgeS003G034082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G034082E2AtanReduced = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G034082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G034082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G034082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((383863700016844440329 : Int) * 2 - (1 : Int) * 615177522025000000000) * (615177522025000000000 : Int) = (76274939004344440329 : Int) * 615177522025000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS003G034082E2AtanReduced - ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (76274939004344440329) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1230355044050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383863700016844440329 : Int) * (1 : Int) * (1230355044050000000000 : Int) = (383863700016844440329 : Int) * 615177522025000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS003G034082E2AtanReduced * ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (383863700016844440329) (1230355044050000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1230355044050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1230355044050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1230355044050000000000 + (383863700016844440329 : Int) * 1) * (1230355044050000000000 : Int) = (1614218744066844440329 : Int) * 1 * 1230355044050000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082E2AtanReduced * ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1614218744066844440329) (1230355044050000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1230355044050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1614218744066844440329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1614218744066844440329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76274939004344440329 : Int) * 1230355044050000000000 * (1614218744066844440329 : Int) = (152549878008688880658 : Int) * 615177522025000000000 * (1614218744066844440329 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082E2AtanReduced - ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082E2AtanReduced * ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (152549878008688880658) (1614218744066844440329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082E2AtanRatio = N3.frac (152549878008688880658) (1614218744066844440329) := rfl
  have hInt35 : (1614218744066844440329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1614218744066844440329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (152549878008688880658 : Int) * 1614218744066844440329 = (152549878008688880658 : Int) * 1614218744066844440329 := rfl
  have hBridge38 : ((q11EdgeS003G034082E2AtanReduced - ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082E2AtanReduced * ((q11EdgeS003G034082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082E2AtanDown_exact : rdn q11EdgeS003G034082E2AtanRatio = q11EdgeS003G034082E2AtanDown := by
  have hBridge1 : q11EdgeS003G034082E2AtanRatio = N3.frac (152549878008688880658) (1614218744066844440329) := rfl
  have hInt2 : 0 < (1614218744066844440329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103908076462 : Int) * 1614218744066844440329 ≤ (152549878008688880658 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1472455699063653520610 rfl
  have hInt4 : (152549878008688880658 : Int) * 1099511627776 < ((103908076462 : Int)+1) * 1614218744066844440329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141763045003190919718 rfl
  have hBridge5 : (rdn q11EdgeS003G034082E2AtanRatio) = N3.frac (103908076462) 1099511627776 := root129_rdn_cert (103908076462 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103908076462 : Int) * 549755813888 = (51954038231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082E2AtanRatio) = q11EdgeS003G034082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082E2AtanUp_exact : rup q11EdgeS003G034082E2AtanRatio = q11EdgeS003G034082E2AtanUp := by
  have hBridge1 : q11EdgeS003G034082E2AtanRatio = N3.frac (152549878008688880658) (1614218744066844440329) := rfl
  have hInt2 : 0 < (1614218744066844440329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103908076463 : Int)-1) * 1614218744066844440329 < (152549878008688880658 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1472455699063653520609 rfl
  have hInt4 : (152549878008688880658 : Int) * 1099511627776 ≤ (103908076463 : Int) * 1614218744066844440329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141763045003190919719 rfl
  have hBridge5 : (rup q11EdgeS003G034082E2AtanRatio) = N3.frac (103908076463) 1099511627776 := root129_rup_cert (103908076463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082E2AtanUp = N3.frac (103908076463) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103908076463 : Int) * 1099511627776 = (103908076463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082E2AtanRatio) = q11EdgeS003G034082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082E2AtanH0 : Rat := ((8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G034082E2AtanH1 : Rat := ((9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G034082E2AtanH2 : Rat := ((19010436562492767434877473123998817804860630861153700097566446326529777717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G034082E2AtanH3 : Rat := ((8980684570320916320634699929479096494421772108319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G034082E2AtanH4 : Rat := ((3300253005143656343957735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G034082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082E2AtanP1 : Rat := ((2699222088508209609361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G034082E2AtanP2 : Rat := ((7285799883090620950100402538582860218828321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G034082E2AtanP3 : Rat := ((19665991976888735286614456292247576768739965645495055992533512881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G034082E2AtanP4 : Rat := ((53082879936443305904285935464316911583157132641021629406728823664049994241954071679041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G034082E2AtanP5 : Rat := ((143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G034082E2AtanP6 : Rat := ((386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G034082E2AtanH6_exact : hsum (-q11EdgeS003G034082E2AtanDown ^ 2) 6 0 = q11EdgeS003G034082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge8 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (-2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082E2AtanH5_exact : hsum (-q11EdgeS003G034082E2AtanDown ^ 2) 5 1 = q11EdgeS003G034082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge8 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (-2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2699222088508209609361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH6)) = q11EdgeS003G034082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E2AtanDown ^ 2) 5 0 q11EdgeS003G034082E2AtanH6 q11EdgeS003G034082E2AtanH5 q11EdgeS003G034082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7b239cf2615e5689 : q11EdgeS003G034082E2AtanH4 = N3.frac (3300253005143656343957735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanH4_exact : hsum (-q11EdgeS003G034082E2AtanDown ^ 2) 4 2 = q11EdgeS003G034082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge8 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (-2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E2AtanH4 = N3.frac (3300253005143656343957735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b239cf2615e5689
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2699222088508209609361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2699222088508209609361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH5) = N3.frac (-2699222088508209609361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2699222088508209609361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300253005143656343957735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH5)) = N3.frac (3300253005143656343957735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300253005143656343957735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300253005143656343957735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH5)) = q11EdgeS003G034082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E2AtanDown ^ 2) 4 1 q11EdgeS003G034082E2AtanH5 q11EdgeS003G034082E2AtanH4 q11EdgeS003G034082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3d87e7cb16ee4d1a : q11EdgeS003G034082E2AtanH3 = N3.frac (8980684570320916320634699929479096494421772108319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanH3_exact : hsum (-q11EdgeS003G034082E2AtanDown ^ 2) 3 3 = q11EdgeS003G034082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge8 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (-2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E2AtanH3 = N3.frac (8980684570320916320634699929479096494421772108319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d87e7cb16ee4d1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E2AtanH4 = N3.frac (3300253005143656343957735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b239cf2615e5689
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2699222088508209609361 : Int) * (3300253005143656343957735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8908115809149355107228567564700669957044357335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH4) = N3.frac (-8908115809149355107228567564700669957044357335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8908115809149355107228567564700669957044357335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8980684570320916320634699929479096494421772108319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH4)) = N3.frac (8980684570320916320634699929479096494421772108319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8980684570320916320634699929479096494421772108319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8980684570320916320634699929479096494421772108319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH4)) = q11EdgeS003G034082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E2AtanDown ^ 2) 3 2 q11EdgeS003G034082E2AtanH4 q11EdgeS003G034082E2AtanH3 q11EdgeS003G034082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51bef4cf32a69223 : q11EdgeS003G034082E2AtanH2 = N3.frac (19010436562492767434877473123998817804860630861153700097566446326529777717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanH2_exact : hsum (-q11EdgeS003G034082E2AtanDown ^ 2) 2 4 = q11EdgeS003G034082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge8 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (-2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E2AtanH2 = N3.frac (19010436562492767434877473123998817804860630861153700097566446326529777717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51bef4cf32a69223
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E2AtanH3 = N3.frac (8980684570320916320634699929479096494421772108319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d87e7cb16ee4d1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2699222088508209609361 : Int) * (8980684570320916320634699929479096494421772108319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-24240862162135076778334025246619349866768641940522286668814164368374159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH3) = N3.frac (-24240862162135076778334025246619349866768641940522286668814164368374159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-24240862162135076778334025246619349866768641940522286668814164368374159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19010436562492767434877473123998817804860630861153700097566446326529777717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH3)) = N3.frac (19010436562492767434877473123998817804860630861153700097566446326529777717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19010436562492767434877473123998817804860630861153700097566446326529777717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19010436562492767434877473123998817804860630861153700097566446326529777717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH3)) = q11EdgeS003G034082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E2AtanDown ^ 2) 2 3 q11EdgeS003G034082E2AtanH3 q11EdgeS003G034082E2AtanH2 q11EdgeS003G034082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3efaccbed7f4973b : q11EdgeS003G034082E2AtanH1 = N3.frac (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanH1_exact : hsum (-q11EdgeS003G034082E2AtanDown ^ 2) 1 5 = q11EdgeS003G034082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge8 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (-2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E2AtanH1 = N3.frac (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3efaccbed7f4973b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E2AtanH2 = N3.frac (19010436562492767434877473123998817804860630861153700097566446326529777717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51bef4cf32a69223
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2699222088508209609361 : Int) * (19010436562492767434877473123998817804860630861153700097566446326529777717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-51313390281664556739674898032390874528013704092874561203274049928599627677803284880290732408837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH2) = N3.frac (-51313390281664556739674898032390874528013704092874561203274049928599627677803284880290732408837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-51313390281664556739674898032390874528013704092874561203274049928599627677803284880290732408837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH2)) = N3.frac (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH2)) = q11EdgeS003G034082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E2AtanDown ^ 2) 1 4 q11EdgeS003G034082E2AtanH2 q11EdgeS003G034082E2AtanH1 q11EdgeS003G034082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bd2f0ec2e374da5b : q11EdgeS003G034082E2AtanH0 = N3.frac (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanH0_exact : hsum (-q11EdgeS003G034082E2AtanDown ^ 2) 0 6 = q11EdgeS003G034082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge8 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (-2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E2AtanH0 = N3.frac (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd2f0ec2e374da5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E2AtanH1 = N3.frac (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3efaccbed7f4973b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2699222088508209609361 : Int) * (9585659369439628979065989440349768080027157090133429928206230079113055775746571071668620245762043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-25873823502907122926430331731890754187407760704691509420462602339932702063023653528056940486312827487146367688791284523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH1) = N3.frac (-25873823502907122926430331731890754187407760704691509420462602339932702063023653528056940486312827487146367688791284523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-25873823502907122926430331731890754187407760704691509420462602339932702063023653528056940486312827487146367688791284523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH1)) = N3.frac (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082E2AtanDown ^ 2)) * q11EdgeS003G034082E2AtanH1)) = q11EdgeS003G034082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E2AtanDown ^ 2) 0 5 q11EdgeS003G034082E2AtanH1 q11EdgeS003G034082E2AtanH0 q11EdgeS003G034082E2AtanH1_exact hBridge33
theorem q11EdgeS003G034082E2AtanP0_exact : (q11EdgeS003G034082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b52eee1ae46b03e5 : q11EdgeS003G034082E2AtanP1 = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanP1_exact : (q11EdgeS003G034082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G034082E2AtanP1 = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b52eee1ae46b03e5
  have hBridge2 : q11EdgeS003G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge10 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2699222088508209609361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E2AtanP0 * (q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2699222088508209609361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2699222088508209609361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E2AtanP0 * (q11EdgeS003G034082E2AtanDown ^ 2)) = q11EdgeS003G034082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2AtanDown ^ 2) 0 q11EdgeS003G034082E2AtanP0 q11EdgeS003G034082E2AtanP1 q11EdgeS003G034082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a50afbce313f92ad : q11EdgeS003G034082E2AtanP2 = N3.frac (7285799883090620950100402538582860218828321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanP2_exact : (q11EdgeS003G034082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G034082E2AtanP2 = N3.frac (7285799883090620950100402538582860218828321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a50afbce313f92ad
  have hBridge2 : q11EdgeS003G034082E2AtanP1 = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b52eee1ae46b03e5
  have hBridge3 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge10 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2699222088508209609361 : Int) * (2699222088508209609361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7285799883090620950100402538582860218828321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E2AtanP1 * (q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (7285799883090620950100402538582860218828321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7285799883090620950100402538582860218828321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7285799883090620950100402538582860218828321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E2AtanP1 * (q11EdgeS003G034082E2AtanDown ^ 2)) = q11EdgeS003G034082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2AtanDown ^ 2) 1 q11EdgeS003G034082E2AtanP1 q11EdgeS003G034082E2AtanP2 q11EdgeS003G034082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3abbba8ba0fb4c16 : q11EdgeS003G034082E2AtanP3 = N3.frac (19665991976888735286614456292247576768739965645495055992533512881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanP3_exact : (q11EdgeS003G034082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G034082E2AtanP3 = N3.frac (19665991976888735286614456292247576768739965645495055992533512881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3abbba8ba0fb4c16
  have hBridge2 : q11EdgeS003G034082E2AtanP2 = N3.frac (7285799883090620950100402538582860218828321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a50afbce313f92ad
  have hBridge3 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge10 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7285799883090620950100402538582860218828321 : Int) * (2699222088508209609361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19665991976888735286614456292247576768739965645495055992533512881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E2AtanP2 * (q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (19665991976888735286614456292247576768739965645495055992533512881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19665991976888735286614456292247576768739965645495055992533512881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19665991976888735286614456292247576768739965645495055992533512881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E2AtanP2 * (q11EdgeS003G034082E2AtanDown ^ 2)) = q11EdgeS003G034082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2AtanDown ^ 2) 2 q11EdgeS003G034082E2AtanP2 q11EdgeS003G034082E2AtanP3 q11EdgeS003G034082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07c89698bc918923 : q11EdgeS003G034082E2AtanP4 = N3.frac (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanP4_exact : (q11EdgeS003G034082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G034082E2AtanP4 = N3.frac (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07c89698bc918923
  have hBridge2 : q11EdgeS003G034082E2AtanP3 = N3.frac (19665991976888735286614456292247576768739965645495055992533512881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3abbba8ba0fb4c16
  have hBridge3 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge10 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19665991976888735286614456292247576768739965645495055992533512881 : Int) * (2699222088508209609361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E2AtanP3 * (q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E2AtanP3 * (q11EdgeS003G034082E2AtanDown ^ 2)) = q11EdgeS003G034082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2AtanDown ^ 2) 3 q11EdgeS003G034082E2AtanP3 q11EdgeS003G034082E2AtanP4 q11EdgeS003G034082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f3018f866a95670 : q11EdgeS003G034082E2AtanP5 = N3.frac (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanP5_exact : (q11EdgeS003G034082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G034082E2AtanP5 = N3.frac (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f3018f866a95670
  have hBridge2 : q11EdgeS003G034082E2AtanP4 = N3.frac (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07c89698bc918923
  have hBridge3 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge10 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53082879936443305904285935464316911583157132641021629406728823664049994241954071679041 : Int) * (2699222088508209609361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E2AtanP4 * (q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E2AtanP4 * (q11EdgeS003G034082E2AtanDown ^ 2)) = q11EdgeS003G034082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2AtanDown ^ 2) 4 q11EdgeS003G034082E2AtanP4 q11EdgeS003G034082E2AtanP5 q11EdgeS003G034082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d9dca59640245f5 : q11EdgeS003G034082E2AtanP6 = N3.frac (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanP6_exact : (q11EdgeS003G034082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G034082E2AtanP6 = N3.frac (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d9dca59640245f5
  have hBridge2 : q11EdgeS003G034082E2AtanP5 = N3.frac (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f3018f866a95670
  have hBridge3 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51954038231 : Int) * (51954038231 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2699222088508209609361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E2AtanDown ^ 2) = (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanDown) := pow_two q11EdgeS003G034082E2AtanDown
  have hBridge10 : (q11EdgeS003G034082E2AtanDown ^ 2) = N3.frac (2699222088508209609361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143282482046077037132846127874367323695167734989773619426967241185006201653321146830480491942916819981102801 : Int) * (2699222088508209609361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E2AtanP5 * (q11EdgeS003G034082E2AtanDown ^ 2)) = N3.frac (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E2AtanP5 * (q11EdgeS003G034082E2AtanDown ^ 2)) = q11EdgeS003G034082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E2AtanDown ^ 2) 5 q11EdgeS003G034082E2AtanP5 q11EdgeS003G034082E2AtanP6 q11EdgeS003G034082E2AtanP5_exact hBridge19
def q11EdgeS003G034082E2AtanSeries : QI := ⟨((1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769 : Rat) / (45045 * 2 ^ 507)), ((1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G034082E2AtanShifted : QI := ⟨((1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G034082E2AtanPositive : QI := ⟨((1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G034082E2AtanValue : QI := ⟨((153346581825 : Rat) / 274877906944), ((306693163651 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8a1d92e18c06e5fa : q11EdgeS003G034082E2AtanSeries.lo = N3.frac (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_658bf7569f22db7f : q11EdgeS003G034082E2AtanSeries.hi = N3.frac (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanSeries_exact : atser q11EdgeS003G034082E2AtanRatio = q11EdgeS003G034082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082E2AtanRatio q11EdgeS003G034082E2AtanDown q11EdgeS003G034082E2AtanUp q11EdgeS003G034082E2AtanH0 q11EdgeS003G034082E2AtanP6 q11EdgeS003G034082E2AtanSeries
    q11EdgeS003G034082E2AtanDown_exact q11EdgeS003G034082E2AtanUp_exact q11EdgeS003G034082E2AtanH0_exact q11EdgeS003G034082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E2AtanDown = N3.frac (51954038231) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082E2AtanUp = N3.frac (103908076463) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082E2AtanH0 = N3.frac (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd2f0ec2e374da5b
  have hBridge7 : q11EdgeS003G034082E2AtanP6 = N3.frac (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d9dca59640245f5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (51954038231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51954038231 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (51954038231 : Int) * (8711915070609532587188569600875957043227075219913725943663750942985598557984197771659170744196966065018131455441648231637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (452619168643672720507835285850113883312533185589710450198763068700736088763929481322645565145765896336161633344199065216122241714147 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanH0) = N3.frac (452619168643672720507835285850113883312533185589710450198763068700736088763929481322645565145765896336161633344199065216122241714147) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51954038231 : Int) * (386751240435052106607485765707560791252596200009471641319499902717794136231202430554920867884426129737953288051381101898192920161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20093288731449370219162403182358922114493993353297412215223617231601057357743513332150481315247175233900991139113609260369621643858124675191 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanP6) = N3.frac (20093288731449370219162403182358922114493993353297412215223617231601057357743513332150481315247175233900991139113609260369621643858124675191) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20093288731449370219162403182358922114493993353297412215223617231601057357743513332150481315247175233900991139113609260369621643858124675191 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (20093288731449370219162403182358922114493993353297412215223617231601057357743513332150481315247175233900991139113609260369621643858124675191 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanP6) / (13 : Rat)) = N3.frac (20093288731449370219162403182358922114493993353297412215223617231601057357743513332150481315247175233900991139113609260369621643858124675191) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((452619168643672720507835285850113883312533185589710450198763068700736088763929481322645565145765896336161633344199065216122241714147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (20093288731449370219162403182358922114493993353297412215223617231601057357743513332150481315247175233900991139113609260369621643858124675191 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanH0) - ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanP6) / (13 : Rat))) = N3.frac (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((452619168643672720507835285850113883312533185589710450198763068700736088763929481322645565145765896336161633344199065216122241714147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (20093288731449370219162403182358922114493993353297412215223617231601057357743513332150481315247175233900991139113609260369621643858124675191 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1778344748134062977129988486220593660393583413176830961068301414543753391126626720482245099353289189860882033153212892427204678013307347742551496792248820399 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanH0) + ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanP6) / (13 : Rat))) = N3.frac (1778344748134062977129988486220593660393583413176830961068301414543753391126626720482245099353289189860882033153212892427204678013307347742551496792248820399) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((103908076463 : Int) * 549755813888 - (51954038231 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G034082E2AtanUp - q11EdgeS003G034082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1778344748134062977129988486220593660393583413176830961068301414543753391126626720482245099353289189860882033153212892427204678013307347742551496792248820399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanH0) + ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G034082E2AtanUp - q11EdgeS003G034082E2AtanDown)) = N3.frac (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082E2AtanSeries.lo = N3.frac (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a1d92e18c06e5fa
  have hBridge52 : q11EdgeS003G034082E2AtanSeries.hi = N3.frac (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_658bf7569f22db7f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanH0) - ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanP6) / (13 : Rat))) = q11EdgeS003G034082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanH0) + ((q11EdgeS003G034082E2AtanDown * q11EdgeS003G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G034082E2AtanUp - q11EdgeS003G034082E2AtanDown)) = q11EdgeS003G034082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6d69f66e4504ae8d : q11EdgeS003G034082E2AtanShifted.lo = N3.frac (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8b16ea1dafb8821 : q11EdgeS003G034082E2AtanShifted.hi = N3.frac (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanShifted_exact : atanS q11EdgeS003G034082E2AtanReduced = q11EdgeS003G034082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082E2AtanReduced q11EdgeS003G034082E2AtanRatio q11EdgeS003G034082E2AtanIndex q11EdgeS003G034082E2AtanSeries q11EdgeS003G034082E2AtanShifted
    q11EdgeS003G034082E2AtanIndex_exact q11EdgeS003G034082E2AtanRatio_exact q11EdgeS003G034082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082E2AtanSeries.lo = N3.frac (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a1d92e18c06e5fa
  have hBridge9 : q11EdgeS003G034082E2AtanSeries.hi = N3.frac (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_658bf7569f22db7f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1778344748133923730639079542084974864939529665846577517694363063477101891459211725154755936805897387025367370228841958558610620701132986264559559988249746769 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G034082E2AtanSeries.lo) = N3.frac (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1778344748151228402355694525046592689594759338011113871631819923514755676923297236836631859895076200165141676200197072616702207472331451021906177067105002159 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G034082E2AtanSeries.hi) = N3.frac (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082E2AtanShifted.lo = N3.frac (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d69f66e4504ae8d
  have hBridge21 : q11EdgeS003G034082E2AtanShifted.hi = N3.frac (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8b16ea1dafb8821
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G034082E2AtanSeries.lo) = q11EdgeS003G034082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G034082E2AtanSeries.hi) = q11EdgeS003G034082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3017b04997924f2f : q11EdgeS003G034082E2AtanPositive.lo = N3.frac (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6317b4a658ea6b5c : q11EdgeS003G034082E2AtanPositive.hi = N3.frac (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E2AtanPositive_exact : atanP q11EdgeS003G034082E2AtanMagnitude = q11EdgeS003G034082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082E2AtanMagnitude q11EdgeS003G034082E2AtanReduced q11EdgeS003G034082E2AtanShifted q11EdgeS003G034082E2AtanPositive
    q11EdgeS003G034082E2AtanReduced_exact q11EdgeS003G034082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E2AtanMagnitude = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hInt5 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (383863700016844440329 : Int) * 1 ≤ (1 : Int) * 615177522025000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231313822008155559671 rfl
  have hBridge8 : q11EdgeS003G034082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082E2AtanShifted.lo = N3.frac (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d69f66e4504ae8d
  have hBridge10 : q11EdgeS003G034082E2AtanShifted.hi = N3.frac (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8b16ea1dafb8821
  have hBridge11 : q11EdgeS003G034082E2AtanPositive.lo = N3.frac (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3017b04997924f2f
  have hBridge12 : q11EdgeS003G034082E2AtanPositive.hi = N3.frac (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6317b4a658ea6b5c
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G034082E2AtanShifted.lo = q11EdgeS003G034082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G034082E2AtanShifted.hi = q11EdgeS003G034082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G034082E2AtanValue_exact : atanI q11EdgeS003G034082E2AtanArgument = q11EdgeS003G034082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082E2AtanArgument q11EdgeS003G034082E2AtanMagnitude q11EdgeS003G034082E2AtanPositive q11EdgeS003G034082E2AtanValue
    q11EdgeS003G034082E2AtanMagnitude_exact q11EdgeS003G034082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E2AtanArgument = N3.frac (383863700016844440329) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (383863700016844440329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383863700016844440329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082E2AtanPositive.lo = N3.frac (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3017b04997924f2f
  have hBridge10 : q11EdgeS003G034082E2AtanPositive.hi = N3.frac (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6317b4a658ea6b5c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (613386327300 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1104329036677682408631346040444547799898846588915994333026370923552792619913813481646457489622774596967772055635630214166826601883719315241999438324407819473192404400472064 rfl
  have hInt13 : (1004127229285157433252540577757017495572998343237903207076169709182953055076085558153637618055923986479777062206912451361327587373019963674474830802230518303521610341225089 : Int) * 1099511627776 < ((613386327300 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 695596255469311128169729763920676856004457133789204073251398359600165715767931700540028122057161349795676317002625930835739210141542007146760126192968180526807595599527935 rfl
  have hBridge14 : (rdn q11EdgeS003G034082E2AtanPositive.lo) = N3.frac (613386327300) 1099511627776 := root129_rdn_cert (613386327300 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((613386327302 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223786018300370979414028132032047246704241348132648667528120088988447663137444593126238332516469077942659820320082647440461632320042490307495002640187032188236276399341567 rfl
  have hInt17 : (200825445857361547070267647861755845222152710502265796368720222012391831846224052352628270671715212439947608893311279777484517016441184993965719669356421263889044195992243 : Int) * 1099511627776 ≤ (613386327302 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136199040129027727946187028840997684476419396408391013727433767642144003998904443311058789819518111410029854207568581560051530085009774170256910263288167811763723600658432 rfl
  have hBridge18 : (rup q11EdgeS003G034082E2AtanPositive.hi) = N3.frac (613386327302) 1099511627776 := root129_rup_cert (613386327302 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082E2AtanValue.lo = N3.frac (153346581825) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G034082E2AtanValue.hi = N3.frac (306693163651) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (613386327300 : Int) * 274877906944 = (153346581825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082E2AtanPositive.lo) = q11EdgeS003G034082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (613386327302 : Int) * 549755813888 = (306693163651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082E2AtanPositive.hi) = q11EdgeS003G034082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082E2 : EV := ⟨⟨((-224524949563 : Rat) / 1099511627776), ((-28065618695 : Rat) / 137438953472)⟩, ⟨((-324200282713 : Rat) / 549755813888), ((-1296801130849 : Rat) / 2199023255552)⟩, ⟨((153346581825 : Rat) / 274877906944), ((306693163651 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G034082E2AtU_exact : edge q11EdgeS003G034082E2U q11EdgeS003G034082Y = q11EdgeS003G034082E2 := by
  refine q11Edge082_exact q11EdgeS003G034082E2U q11EdgeS003G034082Y q11EdgeS003G034082E2LogArgument q11EdgeS003G034082E2AtanArgument q11EdgeS003G034082E2LogValue q11EdgeS003G034082E2AtanValue q11EdgeS003G034082E2
    q11EdgeS003G034082E2LogArgument_exact q11EdgeS003G034082E2AtanArgument_exact q11EdgeS003G034082E2LogValue_exact q11EdgeS003G034082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E2U = N3.frac (383863700016844440329) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (383863700016844440329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383863700016844440329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082E2LogValue.lo = N3.frac (-324200282713) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G034082E2LogValue.hi = N3.frac (-1296801130849) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-324200282713 : Int) * (549755813888 : Int) = (-324200282713 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.lo) = N3.frac (-324200282713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1296801130849 : Int) * (2199023255552 : Int) = (-1296801130849 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.hi) = N3.frac (-1296801130849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082E2AtanValue.lo = N3.frac (153346581825) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G034082E2AtanValue.hi = N3.frac (306693163651) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-324200282713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-873956096601 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.lo) - (1 : Rat)) = N3.frac (-873956096601) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42290206695075057461069086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (383863700016844440329 : Int) * (-873956096601 : Int) * (42290206695075057461069086720000 : Int) = (-19734118876090505001138900248337 : Int) * 1307732443485794605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.lo) - (1 : Rat))) = N3.frac (-19734118876090505001138900248337) (42290206695075057461069086720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (153346581825 : Int) * (1123333615337931213809647616 : Int) = (294798031931585631861328125 : Int) * 261546488697158921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.lo) = N3.frac (294798031931585631861328125) (1123333615337931213809647616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42290206695075057461069086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19734118876090505001138900248337 : Int) * 1123333615337931213809647616 + (294798031931585631861328125 : Int) * 42290206695075057461069086720000) * (718933513816275976838174474240000 : Int) = (-146809280457323780628111304221729 : Int) * 42290206695075057461069086720000 * 1123333615337931213809647616 := rfl
  have hBridge57 : ((q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.lo)) = N3.frac (-146809280457323780628111304221729) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1296801130849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3495824386401 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3495824386401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (77722542034191997496018862080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (383863700016844440329 : Int) * (-3495824386401 : Int) * (77722542034191997496018862080000 : Int) = (-36268110366837912134524180636917 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.hi) - (1 : Rat))) = N3.frac (-36268110366837912134524180636917) (77722542034191997496018862080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (60720735964212498043764736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (306693163651 : Int) * (60720735964212498043764736 : Int) = (15935028753110640364296875 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.hi) = N3.frac (15935028753110640364296875) (60720735964212498043764736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (77722542034191997496018862080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (60720735964212498043764736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (77722542034191997496018862080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-36268110366837912134524180636917 : Int) * 60720735964212498043764736 + (15935028753110640364296875 : Int) * 77722542034191997496018862080000) * (77722542034191997496018862080000 : Int) = (-15871273562856292468224180636917 : Int) * 77722542034191997496018862080000 * 60720735964212498043764736 := rfl
  have hBridge77 : ((q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.hi)) = N3.frac (-15871273562856292468224180636917) (77722542034191997496018862080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (718933513816275976838174474240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-224524949563 : Int) * 718933513816275976838174474240000 ≤ (-146809280457323780628111304221729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494351608990684232390449137975296 rfl
  have hInt80 : (-146809280457323780628111304221729 : Int) * 1099511627776 < ((-224524949563 : Int)+1) * 718933513816275976838174474240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224581904825591744447725336264703 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.lo))) = N3.frac (-224524949563) 1099511627776 := root129_rdn_cert (-224524949563 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (77722542034191997496018862080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-224524949560 : Int)-1) * 77722542034191997496018862080000 < (-15871273562856292468224180636917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5343391481975698636144438673407 rfl
  have hInt84 : (-15871273562856292468224180636917 : Int) * 1099511627776 ≤ (-224524949560 : Int) * 77722542034191997496018862080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72379150552216298859874423406592 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.hi))) = N3.frac (-224524949560) 1099511627776 := root129_rup_cert (-224524949560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082E2.g.lo = N3.frac (-224524949563) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-224524949563 : Int) * 1099511627776 = (-224524949563 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.lo))) = q11EdgeS003G034082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082E2.g.hi = N3.frac (-28065618695) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-224524949560 : Int) * 137438953472 = (-28065618695 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E2AtanValue.hi))) = q11EdgeS003G034082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082E2.l.lo = N3.frac (-324200282713) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-324200282713 : Int) * 549755813888 = (-324200282713 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.lo) = q11EdgeS003G034082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082E2.l.hi = N3.frac (-1296801130849) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1296801130849 : Int) * 2199023255552 = (-1296801130849 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E2LogValue.hi) = q11EdgeS003G034082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082E2.a.lo = N3.frac (153346581825) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (153346581825 : Int) * 274877906944 = (153346581825 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G034082E2AtanValue.lo = q11EdgeS003G034082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082E2.a.hi = N3.frac (306693163651) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (306693163651 : Int) * 549755813888 = (306693163651 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G034082E2AtanValue.hi = q11EdgeS003G034082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082E2_exact : edge (q11EdgeS003G034082X - 2) q11EdgeS003G034082Y = q11EdgeS003G034082E2 := by
  rw [q11EdgeS003G034082E2U_exact]
  exact q11EdgeS003G034082E2AtU_exact

end Li2Lean.P0.Q11Data
end
