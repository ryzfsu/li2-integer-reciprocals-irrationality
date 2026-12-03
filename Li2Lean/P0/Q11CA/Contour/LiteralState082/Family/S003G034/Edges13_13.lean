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
def q11EdgeS003G034082F04U : Rat := ((8884124582674509372829 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082F04LogArgument : Rat := ((79306112984086344684434631458990170923463241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082F04AtanArgument : Rat := ((8884124582674509372829 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082F04U_exact : q11EdgeS003G034082X + frequencyEdge 4 = q11EdgeS003G034082F04U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 2 + (9 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (8884124582674509372829 : Int) * 1307732443485794605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G034082X + frequencyEdge 4) = N3.frac (8884124582674509372829) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082F04U = N3.frac (8884124582674509372829) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8884124582674509372829 : Int) * 1307732443485794605000 = (8884124582674509372829 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X + frequencyEdge 4) = q11EdgeS003G034082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082F04LogArgument_exact : q11EdgeS003G034082F04U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082F04LogArgument := by
  have hBridge1 : q11EdgeS003G034082F04U = N3.frac (8884124582674509372829) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8884124582674509372829 : Int) * (8884124582674509372829 : Int) * (1710164143745326980421736428247106025000000 : Int) = (78927669600481525324334006458990170923463241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082F04U * q11EdgeS003G034082F04U) = N3.frac (78927669600481525324334006458990170923463241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04U ^ 2) = (q11EdgeS003G034082F04U * q11EdgeS003G034082F04U) := pow_two q11EdgeS003G034082F04U
  have hBridge8 : (q11EdgeS003G034082F04U ^ 2) = N3.frac (78927669600481525324334006458990170923463241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78927669600481525324334006458990170923463241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (79306112984086344684434631458990170923463241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082F04U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (79306112984086344684434631458990170923463241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082F04LogArgument = N3.frac (79306112984086344684434631458990170923463241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79306112984086344684434631458990170923463241 : Int) * 1710164143745326980421736428247106025000000 = (79306112984086344684434631458990170923463241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082F04U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082F04AtanArgument_exact : q11EdgeS003G034082F04U / q11EdgeS003G034082Y = q11EdgeS003G034082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G034082F04U = N3.frac (8884124582674509372829) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8884124582674509372829 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (8884124582674509372829 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082F04U / q11EdgeS003G034082Y) = N3.frac (8884124582674509372829) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082F04AtanArgument = N3.frac (8884124582674509372829) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8884124582674509372829 : Int) * 615177522025000000000 = (8884124582674509372829 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082F04U / q11EdgeS003G034082Y) = q11EdgeS003G034082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082F04LogK : Int := 6
def q11EdgeS003G034082F04LogDown : Rat := ((796688815831 : Rat) / 1099511627776)
def q11EdgeS003G034082F04LogUp : Rat := ((99586101979 : Rat) / 137438953472)
def q11EdgeS003G034082F04LogY : Rat := ((-302822811945 : Rat) / 1896200443607)
theorem q11EdgeS003G034082F04LogK_exact : logRed q11EdgeS003G034082F04LogArgument = q11EdgeS003G034082F04LogK := by
  have hBridge1 : q11EdgeS003G034082F04LogArgument = N3.frac (79306112984086344684434631458990170923463241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (781378133819927177592590027201024746970361 : Int) * 79306112984086344684434631458990170923463241 + (-36235154847946455603627402754206899750285780 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082F04LogArgument.num = (79306112984086344684434631458990170923463241 : Int) ∧ q11EdgeS003G034082F04LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (781378133819927177592590027201024746970361) (-36235154847946455603627402754206899750285780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 79306112984086344684434631458990170923463241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79306112984086344684434631458990170923463241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79306112984086344684434631458990170923463241 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (79306112984086344684434631458990170923463241 : Int) * 1 * (54725252599850463373495565703907392800000000 : Int) = (79306112984086344684434631458990170923463241 : Int) * 1710164143745326980421736428247106025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082F04LogArgument / pow2z (5 : Int)) = N3.frac (79306112984086344684434631458990170923463241) (54725252599850463373495565703907392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (54725252599850463373495565703907392800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54725252599850463373495565703907392799999999 rfl
  have hInt41 : (4 : Int) * 54725252599850463373495565703907392800000000 < (79306112984086344684434631458990170923463241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19017328552857180559321631561340941570389722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G034082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G034082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79306112984086344684434631458990170923463241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G034082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G034082F04LogDown_exact : rdn (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK) = q11EdgeS003G034082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogArgument = N3.frac (79306112984086344684434631458990170923463241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109450505199700926746991131407814785600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79306112984086344684434631458990170923463241 : Int) * 1 * (109450505199700926746991131407814785600000000 : Int) = (79306112984086344684434631458990170923463241 : Int) * 1710164143745326980421736428247106025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK) = N3.frac (79306112984086344684434631458990170923463241) (109450505199700926746991131407814785600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (109450505199700926746991131407814785600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (796688815831 : Int) * 109450505199700926746991131407814785600000000 ≤ (79306112984086344684434631458990170923463241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65706122702887262190067142204382389610582016 rfl
  have hInt18 : (79306112984086344684434631458990170923463241 : Int) * 1099511627776 < ((796688815831 : Int)+1) * 109450505199700926746991131407814785600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43744382496813664556923989203432395989417983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK)) = N3.frac (796688815831) 1099511627776 := root129_rdn_cert (796688815831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F04LogDown = N3.frac (796688815831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (796688815831 : Int) * 1099511627776 = (796688815831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK)) = q11EdgeS003G034082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F04LogUp_exact : rup (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK) = q11EdgeS003G034082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogArgument = N3.frac (79306112984086344684434631458990170923463241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109450505199700926746991131407814785600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79306112984086344684434631458990170923463241 : Int) * 1 * (109450505199700926746991131407814785600000000 : Int) = (79306112984086344684434631458990170923463241 : Int) * 1710164143745326980421736428247106025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK) = N3.frac (79306112984086344684434631458990170923463241) (109450505199700926746991131407814785600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (109450505199700926746991131407814785600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((796688815832 : Int)-1) * 109450505199700926746991131407814785600000000 < (79306112984086344684434631458990170923463241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65706122702887262190067142204382389610582015 rfl
  have hInt18 : (79306112984086344684434631458990170923463241 : Int) * 1099511627776 ≤ (796688815832 : Int) * 109450505199700926746991131407814785600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43744382496813664556923989203432395989417984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK)) = N3.frac (796688815832) 1099511627776 := root129_rup_cert (796688815832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F04LogUp = N3.frac (99586101979) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (796688815832 : Int) * 137438953472 = (99586101979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082F04LogArgument / pow2z q11EdgeS003G034082F04LogK)) = q11EdgeS003G034082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F04LogY_exact : logCoordinate q11EdgeS003G034082F04LogDown = q11EdgeS003G034082F04LogY := by
  have hBridge1 : q11EdgeS003G034082F04LogDown = N3.frac (796688815831) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((796688815831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-302822811945 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082F04LogDown - (1 : Rat)) = N3.frac (-302822811945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((796688815831 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1896200443607 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082F04LogDown + (1 : Rat)) = N3.frac (1896200443607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-302822811945 : Int) * 1099511627776 * (1896200443607 : Int) = (-302822811945 : Int) * 1099511627776 * (1896200443607 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082F04LogDown - (1 : Rat)) / (q11EdgeS003G034082F04LogDown + (1 : Rat))) = N3.frac (-302822811945) (1896200443607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082F04LogDown = ((q11EdgeS003G034082F04LogDown - (1 : Rat)) / (q11EdgeS003G034082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082F04LogDown = N3.frac (-302822811945) (1896200443607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt23 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-302822811945 : Int) * 1896200443607 = (-302822811945 : Int) * 1896200443607 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082F04LogDown = q11EdgeS003G034082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082F04LogH0 : Rat := ((46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148 : Rat) / 46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173)
def q11EdgeS003G034082F04LogH1 : Rat := ((13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597 : Rat) / 38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431)
def q11EdgeS003G034082F04LogH2 : Rat := ((3645809045194095959978923295737221774137841511659216189534201287639639025248 : Rat) / 17896421201625176872960585086204214743838028928502075465888210510933691106865)
def q11EdgeS003G034082F04LogH3 : Rat := ((145089648717932557344417484664293215641785114917911 : Rat) / 995468909166143205608740008728327310556403772343277)
def q11EdgeS003G034082F04LogH4 : Rat := ((40376652244597710971022164 : Rat) / 355962036111202975129874451)
def q11EdgeS003G034082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F04LogP1 : Rat := ((91701655434276834683025 : Rat) / 3595576122335383587170449)
def q11EdgeS003G034082F04LogP2 : Rat := ((8409193609386834125785954955057425552223150625 : Rat) / 12928167651508353319594026087380874163070178861601)
def q11EdgeS003G034082F04LogP3 : Rat := ((771136974848114207466286715615141201492054781815053977737338705640625 : Rat) / 46484210913312147721975545678452505828150724489615780430878468859568028849)
def q11EdgeS003G034082F04LogP4 : Rat := ((70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625 : Rat) / 167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201)
def q11EdgeS003G034082F04LogP5 : Rat := ((6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625 : Rat) / 600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249)
def q11EdgeS003G034082F04LogP6 : Rat := ((594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625 : Rat) / 2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801)
theorem q11EdgeS003G034082F04LogH6_exact : hsum (q11EdgeS003G034082F04LogY ^ 2) 6 0 = q11EdgeS003G034082F04LogH6 := by
  have hBridge1 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt2 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge6 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge8 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082F04LogH5_exact : hsum (q11EdgeS003G034082F04LogY ^ 2) 5 1 = q11EdgeS003G034082F04LogH5 := by
  have hBridge1 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt2 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge6 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge8 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91701655434276834683025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3595576122335383587170449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH6)) = q11EdgeS003G034082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 5 0 q11EdgeS003G034082F04LogH6 q11EdgeS003G034082F04LogH5 q11EdgeS003G034082F04LogH6_exact hBridge32
theorem q11EdgeS003G034082F04LogH4_exact : hsum (q11EdgeS003G034082F04LogY ^ 2) 4 2 = q11EdgeS003G034082F04LogH4 := by
  have hBridge1 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt2 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge6 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge8 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogH4 = N3.frac (40376652244597710971022164) (355962036111202975129874451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39551337345689219458874939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91701655434276834683025 : Int) * (1 : Int) * (39551337345689219458874939 : Int) = (91701655434276834683025 : Int) * 3595576122335383587170449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH5) = N3.frac (91701655434276834683025) (39551337345689219458874939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39551337345689219458874939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355962036111202975129874451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39551337345689219458874939 + (91701655434276834683025 : Int) * 9) * (355962036111202975129874451 : Int) = (40376652244597710971022164 : Int) * 9 * 39551337345689219458874939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH5)) = N3.frac (40376652244597710971022164) (355962036111202975129874451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355962036111202975129874451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355962036111202975129874451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40376652244597710971022164 : Int) * 355962036111202975129874451 = (40376652244597710971022164 : Int) * 355962036111202975129874451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH5)) = q11EdgeS003G034082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 4 1 q11EdgeS003G034082F04LogH5 q11EdgeS003G034082F04LogH4 q11EdgeS003G034082F04LogH5_exact hBridge32
theorem q11EdgeS003G034082F04LogH3_exact : hsum (q11EdgeS003G034082F04LogY ^ 2) 3 3 = q11EdgeS003G034082F04LogH3 := by
  have hBridge1 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt2 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge6 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge8 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogH3 = N3.frac (145089648717932557344417484664293215641785114917911) (995468909166143205608740008728327310556403772343277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F04LogH4 = N3.frac (40376652244597710971022164) (355962036111202975129874451) := rfl
  have hInt19 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355962036111202975129874451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142209844166591886515534286961189615793771967477611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91701655434276834683025 : Int) * (40376652244597710971022164 : Int) * (142209844166591886515534286961189615793771967477611 : Int) = (411400650191524404126171100443371406859021062900 : Int) * 3595576122335383587170449 * 355962036111202975129874451 := rfl
  have hBridge23 : ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH4) = N3.frac (411400650191524404126171100443371406859021062900) (142209844166591886515534286961189615793771967477611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142209844166591886515534286961189615793771967477611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (995468909166143205608740008728327310556403772343277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142209844166591886515534286961189615793771967477611 + (411400650191524404126171100443371406859021062900 : Int) * 7) * (995468909166143205608740008728327310556403772343277 : Int) = (145089648717932557344417484664293215641785114917911 : Int) * 7 * 142209844166591886515534286961189615793771967477611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH4)) = N3.frac (145089648717932557344417484664293215641785114917911) (995468909166143205608740008728327310556403772343277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (995468909166143205608740008728327310556403772343277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (995468909166143205608740008728327310556403772343277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145089648717932557344417484664293215641785114917911 : Int) * 995468909166143205608740008728327310556403772343277 = (145089648717932557344417484664293215641785114917911 : Int) * 995468909166143205608740008728327310556403772343277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH4)) = q11EdgeS003G034082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 3 2 q11EdgeS003G034082F04LogH4 q11EdgeS003G034082F04LogH3 q11EdgeS003G034082F04LogH4_exact hBridge32
theorem q11EdgeS003G034082F04LogH2_exact : hsum (q11EdgeS003G034082F04LogY ^ 2) 2 4 = q11EdgeS003G034082F04LogH2 := by
  have hBridge1 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt2 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge6 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge8 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogH2 = N3.frac (3645809045194095959978923295737221774137841511659216189534201287639639025248) (17896421201625176872960585086204214743838028928502075465888210510933691106865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F04LogH3 = N3.frac (145089648717932557344417484664293215641785114917911) (995468909166143205608740008728327310556403772343277) := rfl
  have hInt19 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (995468909166143205608740008728327310556403772343277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3579284240325035374592117017240842948767605785700415093177642102186738221373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91701655434276834683025 : Int) * (145089648717932557344417484664293215641785114917911 : Int) * (3579284240325035374592117017240842948767605785700415093177642102186738221373 : Int) = (13304960973812117077361255699275765074047145191760219271311837090580160775 : Int) * 3595576122335383587170449 * 995468909166143205608740008728327310556403772343277 := rfl
  have hBridge23 : ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH3) = N3.frac (13304960973812117077361255699275765074047145191760219271311837090580160775) (3579284240325035374592117017240842948767605785700415093177642102186738221373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3579284240325035374592117017240842948767605785700415093177642102186738221373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17896421201625176872960585086204214743838028928502075465888210510933691106865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3579284240325035374592117017240842948767605785700415093177642102186738221373 + (13304960973812117077361255699275765074047145191760219271311837090580160775 : Int) * 5) * (17896421201625176872960585086204214743838028928502075465888210510933691106865 : Int) = (3645809045194095959978923295737221774137841511659216189534201287639639025248 : Int) * 5 * 3579284240325035374592117017240842948767605785700415093177642102186738221373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH3)) = N3.frac (3645809045194095959978923295737221774137841511659216189534201287639639025248) (17896421201625176872960585086204214743838028928502075465888210510933691106865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17896421201625176872960585086204214743838028928502075465888210510933691106865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17896421201625176872960585086204214743838028928502075465888210510933691106865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3645809045194095959978923295737221774137841511659216189534201287639639025248 : Int) * 17896421201625176872960585086204214743838028928502075465888210510933691106865 = (3645809045194095959978923295737221774137841511659216189534201287639639025248 : Int) * 17896421201625176872960585086204214743838028928502075465888210510933691106865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH3)) = q11EdgeS003G034082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 2 3 q11EdgeS003G034082F04LogH3 q11EdgeS003G034082F04LogH2 q11EdgeS003G034082F04LogH3_exact hBridge32
theorem q11EdgeS003G034082F04LogH1_exact : hsum (q11EdgeS003G034082F04LogY ^ 2) 1 5 = q11EdgeS003G034082F04LogH1 := by
  have hBridge1 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt2 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge6 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge8 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogH1 = N3.frac (13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597) (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F04LogH2 = N3.frac (3645809045194095959978923295737221774137841511659216189534201287639639025248) (17896421201625176872960585086204214743838028928502075465888210510933691106865) := rfl
  have hInt19 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17896421201625176872960585086204214743838028928502075465888210510933691106865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12869588949564039899711607265932792051470699194706482852102583206790226822484153582695704148045806477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91701655434276834683025 : Int) * (3645809045194095959978923295737221774137841511659216189534201287639639025248 : Int) * (12869588949564039899711607265932792051470699194706482852102583206790226822484153582695704148045806477 : Int) = (66865344968311761552902932684538518091337343369242542828143525878635789997858397743522390010403040 : Int) * 3595576122335383587170449 * 17896421201625176872960585086204214743838028928502075465888210510933691106865 := rfl
  have hBridge23 : ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH2) = N3.frac (66865344968311761552902932684538518091337343369242542828143525878635789997858397743522390010403040) (12869588949564039899711607265932792051470699194706482852102583206790226822484153582695704148045806477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12869588949564039899711607265932792051470699194706482852102583206790226822484153582695704148045806477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12869588949564039899711607265932792051470699194706482852102583206790226822484153582695704148045806477 + (66865344968311761552902932684538518091337343369242542828143525878635789997858397743522390010403040 : Int) * 3) * (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 : Int) = (13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597 : Int) * 3 * 12869588949564039899711607265932792051470699194706482852102583206790226822484153582695704148045806477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH2)) = N3.frac (13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597) (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597 : Int) * 38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 = (13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597 : Int) * 38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH2)) = q11EdgeS003G034082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 1 4 q11EdgeS003G034082F04LogH2 q11EdgeS003G034082F04LogH1 q11EdgeS003G034082F04LogH2_exact hBridge32
theorem q11EdgeS003G034082F04LogH0_exact : hsum (q11EdgeS003G034082F04LogY ^ 2) 0 6 = q11EdgeS003G034082F04LogH0 := by
  have hBridge1 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt2 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge6 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge8 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F04LogH0 = N3.frac (46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148) (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F04LogH1 = N3.frac (13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597) (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431) := rfl
  have hInt19 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91701655434276834683025 : Int) * (13070184984468975184370316063986407605744711224814210480587013784426134192477728775926271318077015597 : Int) * (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) = (399519199969344294779158976416822798034423723491063208819511161862454217340060477823199404327916990107415934554444492046975 : Int) * 3595576122335383587170449 * 38608766848692119699134821797798376154412097584119448556307749620370680467452460748087112444137419431 := rfl
  have hBridge23 : ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH1) = N3.frac (399519199969344294779158976416822798034423723491063208819511161862454217340060477823199404327916990107415934554444492046975) (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 + (399519199969344294779158976416822798034423723491063208819511161862454217340060477823199404327916990107415934554444492046975 : Int) * 1) * (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) = (46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148 : Int) * 1 * 46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH1)) = N3.frac (46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148) (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148 : Int) * 46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 = (46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148 : Int) * 46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F04LogY ^ 2) * q11EdgeS003G034082F04LogH1)) = q11EdgeS003G034082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 0 5 q11EdgeS003G034082F04LogH1 q11EdgeS003G034082F04LogH0 q11EdgeS003G034082F04LogH1_exact hBridge32
theorem q11EdgeS003G034082F04LogP0_exact : (q11EdgeS003G034082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F04LogP0 := by
  have hBridge1 : q11EdgeS003G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082F04LogP1_exact : (q11EdgeS003G034082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F04LogP1 := by
  have hBridge1 : q11EdgeS003G034082F04LogP1 = N3.frac (91701655434276834683025) (3595576122335383587170449) := rfl
  have hBridge2 : q11EdgeS003G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt4 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge8 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge10 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (91701655434276834683025 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1 * 3595576122335383587170449 := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogP0 * (q11EdgeS003G034082F04LogY ^ 2)) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91701655434276834683025 : Int) * 3595576122335383587170449 = (91701655434276834683025 : Int) * 3595576122335383587170449 := rfl
  have hBridge19 : (q11EdgeS003G034082F04LogP0 * (q11EdgeS003G034082F04LogY ^ 2)) = q11EdgeS003G034082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 0 q11EdgeS003G034082F04LogP0 q11EdgeS003G034082F04LogP1 q11EdgeS003G034082F04LogP0_exact hBridge19
theorem q11EdgeS003G034082F04LogP2_exact : (q11EdgeS003G034082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F04LogP2 := by
  have hBridge1 : q11EdgeS003G034082F04LogP2 = N3.frac (8409193609386834125785954955057425552223150625) (12928167651508353319594026087380874163070178861601) := rfl
  have hBridge2 : q11EdgeS003G034082F04LogP1 = N3.frac (91701655434276834683025) (3595576122335383587170449) := rfl
  have hBridge3 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt4 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge8 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge10 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge9.trans hBridge8
  have hInt11 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12928167651508353319594026087380874163070178861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91701655434276834683025 : Int) * (91701655434276834683025 : Int) * (12928167651508353319594026087380874163070178861601 : Int) = (8409193609386834125785954955057425552223150625 : Int) * 3595576122335383587170449 * 3595576122335383587170449 := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogP1 * (q11EdgeS003G034082F04LogY ^ 2)) = N3.frac (8409193609386834125785954955057425552223150625) (12928167651508353319594026087380874163070178861601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12928167651508353319594026087380874163070178861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12928167651508353319594026087380874163070178861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8409193609386834125785954955057425552223150625 : Int) * 12928167651508353319594026087380874163070178861601 = (8409193609386834125785954955057425552223150625 : Int) * 12928167651508353319594026087380874163070178861601 := rfl
  have hBridge19 : (q11EdgeS003G034082F04LogP1 * (q11EdgeS003G034082F04LogY ^ 2)) = q11EdgeS003G034082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 1 q11EdgeS003G034082F04LogP1 q11EdgeS003G034082F04LogP2 q11EdgeS003G034082F04LogP1_exact hBridge19
theorem q11EdgeS003G034082F04LogP3_exact : (q11EdgeS003G034082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F04LogP3 := by
  have hBridge1 : q11EdgeS003G034082F04LogP3 = N3.frac (771136974848114207466286715615141201492054781815053977737338705640625) (46484210913312147721975545678452505828150724489615780430878468859568028849) := rfl
  have hBridge2 : q11EdgeS003G034082F04LogP2 = N3.frac (8409193609386834125785954955057425552223150625) (12928167651508353319594026087380874163070178861601) := rfl
  have hBridge3 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt4 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge8 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge10 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge9.trans hBridge8
  have hInt11 : (12928167651508353319594026087380874163070178861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46484210913312147721975545678452505828150724489615780430878468859568028849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8409193609386834125785954955057425552223150625 : Int) * (91701655434276834683025 : Int) * (46484210913312147721975545678452505828150724489615780430878468859568028849 : Int) = (771136974848114207466286715615141201492054781815053977737338705640625 : Int) * 12928167651508353319594026087380874163070178861601 * 3595576122335383587170449 := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogP2 * (q11EdgeS003G034082F04LogY ^ 2)) = N3.frac (771136974848114207466286715615141201492054781815053977737338705640625) (46484210913312147721975545678452505828150724489615780430878468859568028849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46484210913312147721975545678452505828150724489615780430878468859568028849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46484210913312147721975545678452505828150724489615780430878468859568028849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (771136974848114207466286715615141201492054781815053977737338705640625 : Int) * 46484210913312147721975545678452505828150724489615780430878468859568028849 = (771136974848114207466286715615141201492054781815053977737338705640625 : Int) * 46484210913312147721975545678452505828150724489615780430878468859568028849 := rfl
  have hBridge19 : (q11EdgeS003G034082F04LogP2 * (q11EdgeS003G034082F04LogY ^ 2)) = q11EdgeS003G034082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 2 q11EdgeS003G034082F04LogP2 q11EdgeS003G034082F04LogP3 q11EdgeS003G034082F04LogP2_exact hBridge19
theorem q11EdgeS003G034082F04LogP4_exact : (q11EdgeS003G034082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F04LogP4 := by
  have hBridge1 : q11EdgeS003G034082F04LogP4 = N3.frac (70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625) (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201) := rfl
  have hBridge2 : q11EdgeS003G034082F04LogP3 = N3.frac (771136974848114207466286715615141201492054781815053977737338705640625) (46484210913312147721975545678452505828150724489615780430878468859568028849) := rfl
  have hBridge3 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt4 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge8 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge10 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge9.trans hBridge8
  have hInt11 : (46484210913312147721975545678452505828150724489615780430878468859568028849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (771136974848114207466286715615141201492054781815053977737338705640625 : Int) * (91701655434276834683025 : Int) * (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 : Int) = (70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625 : Int) * 46484210913312147721975545678452505828150724489615780430878468859568028849 * 3595576122335383587170449 := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogP3 * (q11EdgeS003G034082F04LogY ^ 2)) = N3.frac (70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625) (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625 : Int) * 167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 = (70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625 : Int) * 167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 := rfl
  have hBridge19 : (q11EdgeS003G034082F04LogP3 * (q11EdgeS003G034082F04LogY ^ 2)) = q11EdgeS003G034082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 3 q11EdgeS003G034082F04LogP3 q11EdgeS003G034082F04LogP4 q11EdgeS003G034082F04LogP3_exact hBridge19
theorem q11EdgeS003G034082F04LogP5_exact : (q11EdgeS003G034082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F04LogP5 := by
  have hBridge1 : q11EdgeS003G034082F04LogP5 = N3.frac (6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625) (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249) := rfl
  have hBridge2 : q11EdgeS003G034082F04LogP4 = N3.frac (70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625) (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201) := rfl
  have hBridge3 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt4 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge8 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge10 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge9.trans hBridge8
  have hInt11 : (167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70714537160152370997754349660934154383772260223061799623160246942908327549689336201437890625 : Int) * (91701655434276834683025 : Int) * (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 : Int) = (6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625 : Int) * 167137518825507011684566328128997299369749340190993283793540041646626322369924072502541612312283201 * 3595576122335383587170449 := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogP4 * (q11EdgeS003G034082F04LogY ^ 2)) = N3.frac (6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625) (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625 : Int) * 600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 = (6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625 : Int) * 600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 := rfl
  have hBridge19 : (q11EdgeS003G034082F04LogP4 * (q11EdgeS003G034082F04LogY ^ 2)) = q11EdgeS003G034082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 4 q11EdgeS003G034082F04LogP4 q11EdgeS003G034082F04LogP5 q11EdgeS003G034082F04LogP4_exact hBridge19
theorem q11EdgeS003G034082F04LogP6_exact : (q11EdgeS003G034082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F04LogP6 := by
  have hBridge1 : q11EdgeS003G034082F04LogP6 = N3.frac (594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625) (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801) := rfl
  have hBridge2 : q11EdgeS003G034082F04LogP5 = N3.frac (6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625) (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249) := rfl
  have hBridge3 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hInt4 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge8 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge10 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge9.trans hBridge8
  have hInt11 : (600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6484640120854657836654194525667604084238044130956825137393631140418594954222041774217290983770076622250396494140625 : Int) * (91701655434276834683025 : Int) * (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 : Int) = (594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625 : Int) * 600955671835373676371068676964549237718301135755189204354835149493296207394873475046804691916608345605369141388238346327249 * 3595576122335383587170449 := rfl
  have hBridge15 : (q11EdgeS003G034082F04LogP5 * (q11EdgeS003G034082F04LogY ^ 2)) = N3.frac (594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625) (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625 : Int) * 2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 = (594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625 : Int) * 2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 := rfl
  have hBridge19 : (q11EdgeS003G034082F04LogP5 * (q11EdgeS003G034082F04LogY ^ 2)) = q11EdgeS003G034082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04LogY ^ 2) 5 q11EdgeS003G034082F04LogP5 q11EdgeS003G034082F04LogP6 q11EdgeS003G034082F04LogP5_exact hBridge19
def q11EdgeS003G034082F04LogPositive : QI := ⟨((2109262345627 : Rat) / 549755813888), ((4218524691455 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F04LogPositive_exact : logPos q11EdgeS003G034082F04LogArgument q11EdgeS003G034082F04LogK = q11EdgeS003G034082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082F04LogArgument q11EdgeS003G034082F04LogK q11EdgeS003G034082F04LogDown q11EdgeS003G034082F04LogUp q11EdgeS003G034082F04LogY q11EdgeS003G034082F04LogH0 q11EdgeS003G034082F04LogP6 q11EdgeS003G034082F04LogPositive
    q11EdgeS003G034082F04LogDown_exact q11EdgeS003G034082F04LogUp_exact q11EdgeS003G034082F04LogY_exact q11EdgeS003G034082F04LogH0_exact q11EdgeS003G034082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F04LogDown = N3.frac (796688815831) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082F04LogUp = N3.frac (99586101979) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G034082F04LogY = N3.frac (-302822811945) (1896200443607) := rfl
  have hBridge7 : q11EdgeS003G034082F04LogH0 = N3.frac (46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148) (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173) := rfl
  have hBridge8 : q11EdgeS003G034082F04LogP6 = N3.frac (594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625) (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (796688815831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796688815830 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1896200443607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896200443606 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-302822811945 : Int) * 1 < (0 : Int) * 1896200443607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302822811944 rfl
  have hBridge16 : q11EdgeS003G034082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082F04LogY) = N3.frac (302822811945) (1896200443607) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-302822811945) (1896200443607))
  have hInt18 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-302822811945 : Int) * (46673105931293117375351447102687114102343611176640631944141817672846262186745318056427160681906759601720839821448797159245148 : Int) * (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 : Int) = (-14133681180321039773628863244260635057988756851116046264066817397554801187072941921410654977767348626896232975638056479600543670957692860 : Int) * 1896200443607 * 46273586731323773080572288126270291304309187453149568735322306510983807969405257578603961277578842611613423886894352667198173 := rfl
  have hBridge22 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0) = N3.frac (-14133681180321039773628863244260635057988756851116046264066817397554801187072941921410654977767348626896232975638056479600543670957692860) (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14133681180321039773628863244260635057988756851116046264066817397554801187072941921410654977767348626896232975638056479600543670957692860 : Int) * (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 : Int) = (-28267362360642079547257726488521270115977513702232092528133634795109602374145883842821309955534697253792465951276112959201087341915385720 : Int) * 1 * 87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) = N3.frac (-28267362360642079547257726488521270115977513702232092528133634795109602374145883842821309955534697253792465951276112959201087341915385720) (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4097275529497121483722283244731424555698422981994063741763412568469196074485255444239263610429466892091669985929273687931221026572840063092253133908566339577207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302822811945 : Int) * (594652233977901123823218798697884694717178114734259985825499865941629182969892229307195966158632205060350616556765844867042241191650390625 : Int) * (4097275529497121483722283244731424555698422981994063741763412568469196074485255444239263610429466892091669985929273687931221026572840063092253133908566339577207 : Int) = (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625 : Int) * 1896200443607 * 2160781864233288174657744936891238443300712406230848724246019698272933120305987102975025219379524522096263744526950094697010003331042883355296264801 := rfl
  have hBridge32 : ((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) = N3.frac (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625) (4097275529497121483722283244731424555698422981994063741763412568469196074485255444239263610429466892091669985929273687931221026572840063092253133908566339577207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1896200443607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-302822811945 : Int) * (-302822811945 : Int) * (3595576122335383587170449 : Int) = (91701655434276834683025 : Int) * 1896200443607 * 1896200443607 := rfl
  have hBridge37 : (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) = N3.frac (91701655434276834683025) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082F04LogY ^ 2) = (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogY) := pow_two q11EdgeS003G034082F04LogY
  have hBridge39 : (q11EdgeS003G034082F04LogY ^ 2) = N3.frac (91701655434276834683025) (3595576122335383587170449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3595576122335383587170449 - (91701655434276834683025 : Int) * 1) * (3595576122335383587170449 : Int) = (3503874466901106752487424 : Int) * 1 * 3595576122335383587170449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2)) = N3.frac (3503874466901106752487424) (3595576122335383587170449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4097275529497121483722283244731424555698422981994063741763412568469196074485255444239263610429466892091669985929273687931221026572840063092253133908566339577207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3595576122335383587170449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3992778520939505797123010677093391980909979961653689178218752948438221247303805581322307998097574198057706750662256597119375653725429655697556349716356380229632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3503874466901106752487424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625 : Int) * 3595576122335383587170449 * (3992778520939505797123010677093391980909979961653689178218752948438221247303805581322307998097574198057706750662256597119375653725429655697556349716356380229632 : Int) = (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625 : Int) * 4097275529497121483722283244731424555698422981994063741763412568469196074485255444239263610429466892091669985929273687931221026572840063092253133908566339577207 * (3503874466901106752487424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))) = N3.frac (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625) (3992778520939505797123010677093391980909979961653689178218752948438221247303805581322307998097574198057706750662256597119375653725429655697556349716356380229632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3992778520939505797123010677093391980909979961653689178218752948438221247303805581322307998097574198057706750662256597119375653725429655697556349716356380229632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625 : Int) * (1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 : Int) = (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625 : Int) * 1 * 3992778520939505797123010677093391980909979961653689178218752948438221247303805581322307998097574198057706750662256597119375653725429655697556349716356380229632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2)))) = N3.frac (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625) (1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G034082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G034082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G034082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99586101979 : Int) * 1099511627776 - (796688815831 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G034082F04LogUp - q11EdgeS003G034082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (796688815831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (796688815831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (796688815831 : Int) = (1 : Int) * 1099511627776 * (796688815831 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082F04LogUp - q11EdgeS003G034082F04LogDown) / q11EdgeS003G034082F04LogDown) = N3.frac (1) (796688815831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28267362360642079547257726488521270115977513702232092528133634795109602374145883842821309955534697253792465951276112959201087341915385720 : Int) * 1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 - (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625 : Int) * 87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011) * (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) = (-49522644624913306639417742995994934349846625761117953995012122931570986370099755221255573851365203021151597328541447505833710140262365946929958379481425987795765 : Int) * 87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 * 1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) = N3.frac (-49522644624913306639417742995994934349846625761117953995012122931570986370099755221255573851365203021151597328541447505833710140262365946929958379481425987795765) (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49522644624913306639417742995994934349846625761117953995012122931570986370099755221255573851365203021151597328541447505833710140262365946929958379481425987795765 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832) * (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 : Int) = (281233343438657488797762623737190641920993856293589197096006896238873424531255925492382400007086782311697864792516632630101307212510917595462534484212637126133000354550582644807 : Int) * 153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) + ((q11EdgeS003G034082F04LogK : Rat) * L2.lo)) = N3.frac (281233343438657488797762623737190641920993856293589197096006896238873424531255925492382400007086782311697864792516632630101307212510917595462534484212637126133000354550582644807) (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28267362360642079547257726488521270115977513702232092528133634795109602374145883842821309955534697253792465951276112959201087341915385720 : Int) * 1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 + (180074261622564091305322745702678347777633763199242445336373711489664684421415671152409821695318064271411232133334306857571376132750478944420166015625 : Int) * 87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011) * (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) = (-49522644597181870349542872934975231511634160203362354462328786349769434800691393820357560493894090480072615430744117757300226884196374022486384622040720421389515 : Int) * 87743995687223127637726177698464745201616195879347930765238895576249921089580351304506930046312451823059008784325201721084279280379930011 * 1996389260469752898561505338546695990454989980826844589109376474219110623651902790661153999048787099028853375331128298559687826862714827848778174858178190114816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) = N3.frac (-49522644597181870349542872934975231511634160203362354462328786349769434800691393820357560493894090480072615430744117757300226884196374022486384622040720421389515) (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (796688815831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49522644597181870349542872934975231511634160203362354462328786349769434800691393820357560493894090480072615430744117757300226884196374022486384622040720421389515 : Int) * 796688815831 + (1 : Int) * 153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832) * (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) = (-49522644596988919262491614885306691265096949000776798244654172935655144465906291747831568406742961800672028296803579378339917913280196157183875968548489294218443 : Int) * 153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 * 796688815831 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) + ((q11EdgeS003G034082F04LogUp - q11EdgeS003G034082F04LogDown) / q11EdgeS003G034082F04LogDown)) = N3.frac (-49522644596988919262491614885306691265096949000776798244654172935655144465906291747831568406742961800672028296803579378339917913280196157183875968548489294218443) (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49522644596988919262491614885306691265096949000776798244654172935655144465906291747831568406742961800672028296803579378339917913280196157183875968548489294218443 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832) * (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 : Int) = (281233343451972874319579096720086144451990699739724588950268368639089452794520579367978081461148967746880923616721271953929585986002372227115680363454347285455480325856657895353 : Int) * 153721973056170973189235911068095591265034228523667033361421988514871518021196514880908857926756606625221709900496878989095962668429041744355919464079720638840832 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) + ((q11EdgeS003G034082F04LogUp - q11EdgeS003G034082F04LogDown) / q11EdgeS003G034082F04LogDown)) + ((q11EdgeS003G034082F04LogK : Rat) * L2.hi)) = N3.frac (281233343451972874319579096720086144451990699739724588950268368639089452794520579367978081461148967746880923616721271953929585986002372227115680363454347285455480325856657895353) (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4218524691254 : Int) * 73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 ≤ (281233343438657488797762623737190641920993856293589197096006896238873424531255925492382400007086782311697864792516632630101307212510917595462534484212637126133000354550582644807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39526944560344546690351146196457551714324196794957831402879962910676449129967493287412592518061792331015551160943938148281991226102987131912134841307475238696252720959803359232 rfl
  have hInt115 : (281233343438657488797762623737190641920993856293589197096006896238873424531255925492382400007086782311697864792516632630101307212510917595462534484212637126133000354550582644807 : Int) * 1099511627776 < ((4218524691254 : Int)+1) * 73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33773404225137370304333030757857438932531266482700170192341551083002367675488913725960237837943211896251575828657616240286869146644930875154553440743477977303747279040196640767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) + ((q11EdgeS003G034082F04LogK : Rat) * L2.lo))) = N3.frac (4218524691254) 1099511627776 := root129_rdn_cert (4218524691254 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4218524691455 : Int)-1) * 73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 < (281233343451972874319579096720086144451990699739724588950268368639089452794520579367978081461148967746880923616721271953929585986002372227115680363454347285455480325856657895353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19878397021374517508075948899326655721393615425999993442600133962654934680120807804734596683144895217593764714043838576407997551524305234813944261773086598596824166739296124927 rfl
  have hInt119 : (281233343451972874319579096720086144451990699739724588950268368639089452794520579367978081461148967746880923616721271953929585986002372227115680363454347285455480325856657895353 : Int) * 1099511627776 ≤ (4218524691455 : Int) * 73300348785481916994684176954314990646855463277658001595221513993678816805456407013372830356005004227267126989601554388568860372747918007066688282050953216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53421951764107399486608228054988334925461847851658008152621380031023882125335599208638233672860109009673362275557715812160862821223612772252744020277866617403175833260703875072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) + ((q11EdgeS003G034082F04LogUp - q11EdgeS003G034082F04LogDown) / q11EdgeS003G034082F04LogDown)) + ((q11EdgeS003G034082F04LogK : Rat) * L2.hi))) = N3.frac (4218524691455) 1099511627776 := root129_rup_cert (4218524691455 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082F04LogPositive.lo = N3.frac (2109262345627) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G034082F04LogPositive.hi = N3.frac (4218524691455) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4218524691254 : Int) * 549755813888 = (2109262345627 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) + ((q11EdgeS003G034082F04LogK : Rat) * L2.lo))) = q11EdgeS003G034082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4218524691455 : Int) * 1099511627776 = (4218524691455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082F04LogY * q11EdgeS003G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F04LogY) * q11EdgeS003G034082F04LogP6) / ((1 : Rat) - (q11EdgeS003G034082F04LogY ^ 2))))) + ((q11EdgeS003G034082F04LogUp - q11EdgeS003G034082F04LogDown) / q11EdgeS003G034082F04LogDown)) + ((q11EdgeS003G034082F04LogK : Rat) * L2.hi))) = q11EdgeS003G034082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082F04LogValue : QI := ⟨((2109262345627 : Rat) / 549755813888), ((4218524691455 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F04LogValue_exact : logI q11EdgeS003G034082F04LogArgument = q11EdgeS003G034082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082F04LogArgument q11EdgeS003G034082F04LogK q11EdgeS003G034082F04LogPositive q11EdgeS003G034082F04LogValue q11EdgeS003G034082F04LogK_exact q11EdgeS003G034082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F04LogArgument = N3.frac (79306112984086344684434631458990170923463241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (79306112984086344684434631458990170923463241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79306112984086344684434631458990170923463240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F04LogPositive.lo = N3.frac (2109262345627) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G034082F04LogPositive.hi = N3.frac (4218524691455) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082F04LogValue.lo = N3.frac (2109262345627) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G034082F04LogValue.hi = N3.frac (4218524691455) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2109262345627 : Int) * 549755813888 = (2109262345627 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G034082F04LogPositive.lo = q11EdgeS003G034082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4218524691455 : Int) * 1099511627776 = (4218524691455 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082F04LogPositive.hi = q11EdgeS003G034082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082F04AtanMagnitude : Rat := ((8884124582674509372829 : Rat) / 615177522025000000000)
def q11EdgeS003G034082F04AtanReduced : Rat := ((615177522025000000000 : Rat) / 8884124582674509372829)
def q11EdgeS003G034082F04AtanRatio : Rat := ((615177522025000000000 : Rat) / 8884124582674509372829)
def q11EdgeS003G034082F04AtanDown : Rat := ((76135226641 : Rat) / 1099511627776)
def q11EdgeS003G034082F04AtanUp : Rat := ((38067613321 : Rat) / 549755813888)
def q11EdgeS003G034082F04AtanIndex : Nat := 0
theorem q11EdgeS003G034082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082F04AtanArgument = q11EdgeS003G034082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082F04AtanArgument = N3.frac (8884124582674509372829) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (8884124582674509372829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8884124582674509372829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082F04AtanMagnitude = N3.frac (8884124582674509372829) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8884124582674509372829 : Int) * 615177522025000000000 = (8884124582674509372829 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082F04AtanArgument = q11EdgeS003G034082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082F04AtanMagnitude = q11EdgeS003G034082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G034082F04AtanMagnitude = N3.frac (8884124582674509372829) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (8884124582674509372829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8268947060649509372828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (8884124582674509372829 : Int) = (615177522025000000000 : Int) * 1 * (8884124582674509372829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082F04AtanMagnitude) = N3.frac (615177522025000000000) (8884124582674509372829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082F04AtanReduced = N3.frac (615177522025000000000) (8884124582674509372829) := rfl
  have hInt14 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 8884124582674509372829 = (615177522025000000000 : Int) * 8884124582674509372829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082F04AtanMagnitude) = q11EdgeS003G034082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082F04AtanIndex_exact : atIdx q11EdgeS003G034082F04AtanReduced = q11EdgeS003G034082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G034082F04AtanReduced = N3.frac (615177522025000000000) (8884124582674509372829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8884124582674509372829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8884124582674509372828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (615177522025000000000 : Int) * 8 < (1 : Int) * 8884124582674509372829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962704406474509372828 rfl
  have hBridge13 : q11EdgeS003G034082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G034082F04AtanIndex]
theorem q11EdgeS003G034082F04AtanRatio_exact : (q11EdgeS003G034082F04AtanReduced - (q11EdgeS003G034082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082F04AtanReduced * ((q11EdgeS003G034082F04AtanIndex : Rat) / 4)) = q11EdgeS003G034082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G034082F04AtanReduced = N3.frac (615177522025000000000) (8884124582674509372829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G034082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G034082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G034082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 1 - (0 : Int) * 8884124582674509372829) * (8884124582674509372829 : Int) = (615177522025000000000 : Int) * 8884124582674509372829 * 1 := rfl
  have hBridge16 : (q11EdgeS003G034082F04AtanReduced - ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (615177522025000000000) (8884124582674509372829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8884124582674509372829 * 1 := rfl
  have hBridge22 : (q11EdgeS003G034082F04AtanReduced * ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082F04AtanReduced * ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (615177522025000000000 : Int) * 1 * (8884124582674509372829 : Int) = (615177522025000000000 : Int) * 8884124582674509372829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F04AtanReduced - ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F04AtanReduced * ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (615177522025000000000) (8884124582674509372829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082F04AtanRatio = N3.frac (615177522025000000000) (8884124582674509372829) := rfl
  have hInt35 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8884124582674509372829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (615177522025000000000 : Int) * 8884124582674509372829 = (615177522025000000000 : Int) * 8884124582674509372829 := rfl
  have hBridge38 : ((q11EdgeS003G034082F04AtanReduced - ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F04AtanReduced * ((q11EdgeS003G034082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082F04AtanDown_exact : rdn q11EdgeS003G034082F04AtanRatio = q11EdgeS003G034082F04AtanDown := by
  have hBridge1 : q11EdgeS003G034082F04AtanRatio = N3.frac (615177522025000000000) (8884124582674509372829) := rfl
  have hInt2 : 0 < (8884124582674509372829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76135226641 : Int) * 8884124582674509372829 ≤ (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4110528732585317662611 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 < ((76135226641 : Int)+1) * 8884124582674509372829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4773595850089191710217 rfl
  have hBridge5 : (rdn q11EdgeS003G034082F04AtanRatio) = N3.frac (76135226641) 1099511627776 := root129_rdn_cert (76135226641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76135226641 : Int) * 1099511627776 = (76135226641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082F04AtanRatio) = q11EdgeS003G034082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082F04AtanUp_exact : rup q11EdgeS003G034082F04AtanRatio = q11EdgeS003G034082F04AtanUp := by
  have hBridge1 : q11EdgeS003G034082F04AtanRatio = N3.frac (615177522025000000000) (8884124582674509372829) := rfl
  have hInt2 : 0 < (8884124582674509372829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76135226642 : Int)-1) * 8884124582674509372829 < (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4110528732585317662610 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 ≤ (76135226642 : Int) * 8884124582674509372829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4773595850089191710218 rfl
  have hBridge5 : (rup q11EdgeS003G034082F04AtanRatio) = N3.frac (76135226642) 1099511627776 := root129_rup_cert (76135226642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F04AtanUp = N3.frac (38067613321) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76135226642 : Int) * 549755813888 = (38067613321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082F04AtanRatio) = q11EdgeS003G034082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082F04AtanH0 : Rat := ((8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G034082F04AtanH1 : Rat := ((2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G034082F04AtanH2 : Rat := ((1220247101554011353323303047560759900518804796666694568337518669773639555493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G034082F04AtanH3 : Rat := ((144151191675556252550967274935920763462135538259455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G034082F04AtanH4 : Rat := ((13246014861139832996482007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G034082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F04AtanP1 : Rat := ((5796572735676436142881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G034082F04AtanP2 : Rat := ((33600255479987402831042703754465724646980161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G034082F04AtanP3 : Rat := ((194766324827057744610582810261317460239771033397632210471368383841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G034082F04AtanP4 : Rat := ((1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G034082F04AtanP5 : Rat := ((6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G034082F04AtanP6 : Rat := ((37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G034082F04AtanH6_exact : hsum (-q11EdgeS003G034082F04AtanDown ^ 2) 6 0 = q11EdgeS003G034082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge8 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (-5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082F04AtanH5_exact : hsum (-q11EdgeS003G034082F04AtanDown ^ 2) 5 1 = q11EdgeS003G034082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge8 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (-5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5796572735676436142881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH6)) = q11EdgeS003G034082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F04AtanDown ^ 2) 5 0 q11EdgeS003G034082F04AtanH6 q11EdgeS003G034082F04AtanH5 q11EdgeS003G034082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f14f3bcf8319798 : q11EdgeS003G034082F04AtanH4 = N3.frac (13246014861139832996482007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanH4_exact : hsum (-q11EdgeS003G034082F04AtanDown ^ 2) 4 2 = q11EdgeS003G034082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge8 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (-5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F04AtanH4 = N3.frac (13246014861139832996482007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f14f3bcf8319798
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5796572735676436142881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5796572735676436142881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH5) = N3.frac (-5796572735676436142881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5796572735676436142881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13246014861139832996482007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH5)) = N3.frac (13246014861139832996482007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13246014861139832996482007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13246014861139832996482007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH5)) = q11EdgeS003G034082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F04AtanDown ^ 2) 4 1 q11EdgeS003G034082F04AtanH5 q11EdgeS003G034082F04AtanH4 q11EdgeS003G034082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70934c6b8363cf6a : q11EdgeS003G034082F04AtanH3 = N3.frac (144151191675556252550967274935920763462135538259455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanH3_exact : hsum (-q11EdgeS003G034082F04AtanDown ^ 2) 3 3 = q11EdgeS003G034082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge8 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (-5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F04AtanH3 = N3.frac (144151191675556252550967274935920763462135538259455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70934c6b8363cf6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F04AtanH4 = N3.frac (13246014861139832996482007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f14f3bcf8319798
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5796572735676436142881 : Int) * (13246014861139832996482007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-76781488600448050171074786141607926257397642167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH4) = N3.frac (-76781488600448050171074786141607926257397642167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-76781488600448050171074786141607926257397642167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144151191675556252550967274935920763462135538259455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH4)) = N3.frac (144151191675556252550967274935920763462135538259455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144151191675556252550967274935920763462135538259455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144151191675556252550967274935920763462135538259455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH4)) = q11EdgeS003G034082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F04AtanDown ^ 2) 3 2 q11EdgeS003G034082F04AtanH4 q11EdgeS003G034082F04AtanH3 q11EdgeS003G034082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d35589fef5ec739 : q11EdgeS003G034082F04AtanH2 = N3.frac (1220247101554011353323303047560759900518804796666694568337518669773639555493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanH2_exact : hsum (-q11EdgeS003G034082F04AtanDown ^ 2) 2 4 = q11EdgeS003G034082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge8 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (-5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F04AtanH2 = N3.frac (1220247101554011353323303047560759900518804796666694568337518669773639555493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d35589fef5ec739
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F04AtanH3 = N3.frac (144151191675556252550967274935920763462135538259455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70934c6b8363cf6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5796572735676436142881 : Int) * (144151191675556252550967274935920763462135538259455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-835582867481797415584424090816526189928308773621873928150885544429189855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH3) = N3.frac (-835582867481797415584424090816526189928308773621873928150885544429189855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-835582867481797415584424090816526189928308773621873928150885544429189855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220247101554011353323303047560759900518804796666694568337518669773639555493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH3)) = N3.frac (1220247101554011353323303047560759900518804796666694568337518669773639555493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220247101554011353323303047560759900518804796666694568337518669773639555493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220247101554011353323303047560759900518804796666694568337518669773639555493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH3)) = q11EdgeS003G034082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F04AtanDown ^ 2) 2 3 q11EdgeS003G034082F04AtanH3 q11EdgeS003G034082F04AtanH2 q11EdgeS003G034082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ada446ce534e53f2 : q11EdgeS003G034082F04AtanH1 = N3.frac (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanH1_exact : hsum (-q11EdgeS003G034082F04AtanDown ^ 2) 1 5 = q11EdgeS003G034082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge8 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (-5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F04AtanH1 = N3.frac (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ada446ce534e53f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F04AtanH2 = N3.frac (1220247101554011353323303047560759900518804796666694568337518669773639555493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d35589fef5ec739
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5796572735676436142881 : Int) * (1220247101554011353323303047560759900518804796666694568337518669773639555493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7073251079656177583291225426568407089695289161741654204863235358325292066628249985641856276395333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH2) = N3.frac (-7073251079656177583291225426568407089695289161741654204863235358325292066628249985641856276395333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7073251079656177583291225426568407089695289161741654204863235358325292066628249985641856276395333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH2)) = N3.frac (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH2)) = q11EdgeS003G034082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F04AtanDown ^ 2) 1 4 q11EdgeS003G034082F04AtanH2 q11EdgeS003G034082F04AtanH1 q11EdgeS003G034082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c491b1831a81b317 : q11EdgeS003G034082F04AtanH0 = N3.frac (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanH0_exact : hsum (-q11EdgeS003G034082F04AtanDown ^ 2) 0 6 = q11EdgeS003G034082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge8 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (-5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F04AtanH0 = N3.frac (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c491b1831a81b317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F04AtanH1 = N3.frac (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ada446ce534e53f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5796572735676436142881 : Int) * (2459991775408994967582958845199264285276428434160192295083969821676338491210011585290879354135349947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14259521255324051050920231874813697310724559296623039768911768940451731216967138108908293667640865587203927619961827777307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH1) = N3.frac (-14259521255324051050920231874813697310724559296623039768911768940451731216967138108908293667640865587203927619961827777307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14259521255324051050920231874813697310724559296623039768911768940451731216967138108908293667640865587203927619961827777307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH1)) = N3.frac (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F04AtanDown ^ 2)) * q11EdgeS003G034082F04AtanH1)) = q11EdgeS003G034082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F04AtanDown ^ 2) 0 5 q11EdgeS003G034082F04AtanH1 q11EdgeS003G034082F04AtanH0 q11EdgeS003G034082F04AtanH1_exact hBridge33
theorem q11EdgeS003G034082F04AtanP0_exact : (q11EdgeS003G034082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c996ebc377181822 : q11EdgeS003G034082F04AtanP1 = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanP1_exact : (q11EdgeS003G034082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G034082F04AtanP1 = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c996ebc377181822
  have hBridge2 : q11EdgeS003G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge10 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5796572735676436142881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04AtanP0 * (q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5796572735676436142881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5796572735676436142881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F04AtanP0 * (q11EdgeS003G034082F04AtanDown ^ 2)) = q11EdgeS003G034082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04AtanDown ^ 2) 0 q11EdgeS003G034082F04AtanP0 q11EdgeS003G034082F04AtanP1 q11EdgeS003G034082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bee8082968b40960 : q11EdgeS003G034082F04AtanP2 = N3.frac (33600255479987402831042703754465724646980161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanP2_exact : (q11EdgeS003G034082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G034082F04AtanP2 = N3.frac (33600255479987402831042703754465724646980161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bee8082968b40960
  have hBridge2 : q11EdgeS003G034082F04AtanP1 = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c996ebc377181822
  have hBridge3 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge10 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5796572735676436142881 : Int) * (5796572735676436142881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33600255479987402831042703754465724646980161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04AtanP1 * (q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (33600255479987402831042703754465724646980161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33600255479987402831042703754465724646980161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33600255479987402831042703754465724646980161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F04AtanP1 * (q11EdgeS003G034082F04AtanDown ^ 2)) = q11EdgeS003G034082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04AtanDown ^ 2) 1 q11EdgeS003G034082F04AtanP1 q11EdgeS003G034082F04AtanP2 q11EdgeS003G034082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d97ca65f7925d2ee : q11EdgeS003G034082F04AtanP3 = N3.frac (194766324827057744610582810261317460239771033397632210471368383841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanP3_exact : (q11EdgeS003G034082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G034082F04AtanP3 = N3.frac (194766324827057744610582810261317460239771033397632210471368383841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d97ca65f7925d2ee
  have hBridge2 : q11EdgeS003G034082F04AtanP2 = N3.frac (33600255479987402831042703754465724646980161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bee8082968b40960
  have hBridge3 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge10 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33600255479987402831042703754465724646980161 : Int) * (5796572735676436142881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (194766324827057744610582810261317460239771033397632210471368383841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04AtanP2 * (q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (194766324827057744610582810261317460239771033397632210471368383841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194766324827057744610582810261317460239771033397632210471368383841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (194766324827057744610582810261317460239771033397632210471368383841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F04AtanP2 * (q11EdgeS003G034082F04AtanDown ^ 2)) = q11EdgeS003G034082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04AtanDown ^ 2) 2 q11EdgeS003G034082F04AtanP2 q11EdgeS003G034082F04AtanP3 q11EdgeS003G034082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_db6d1dda4b40521b : q11EdgeS003G034082F04AtanP4 = N3.frac (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanP4_exact : (q11EdgeS003G034082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G034082F04AtanP4 = N3.frac (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db6d1dda4b40521b
  have hBridge2 : q11EdgeS003G034082F04AtanP3 = N3.frac (194766324827057744610582810261317460239771033397632210471368383841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d97ca65f7925d2ee
  have hBridge3 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge10 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194766324827057744610582810261317460239771033397632210471368383841 : Int) * (5796572735676436142881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04AtanP3 * (q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F04AtanP3 * (q11EdgeS003G034082F04AtanDown ^ 2)) = q11EdgeS003G034082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04AtanDown ^ 2) 3 q11EdgeS003G034082F04AtanP3 q11EdgeS003G034082F04AtanP4 q11EdgeS003G034082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fa781c3b8669877 : q11EdgeS003G034082F04AtanP5 = N3.frac (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanP5_exact : (q11EdgeS003G034082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G034082F04AtanP5 = N3.frac (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fa781c3b8669877
  have hBridge2 : q11EdgeS003G034082F04AtanP4 = N3.frac (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db6d1dda4b40521b
  have hBridge3 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge10 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1128977168320423494209420400568672816751910385317539080042201236723253583586456727585921 : Int) * (5796572735676436142881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04AtanP4 * (q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F04AtanP4 * (q11EdgeS003G034082F04AtanDown ^ 2)) = q11EdgeS003G034082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04AtanDown ^ 2) 4 q11EdgeS003G034082F04AtanP4 q11EdgeS003G034082F04AtanP5 q11EdgeS003G034082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1310f1ca8299631a : q11EdgeS003G034082F04AtanP6 = N3.frac (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanP6_exact : (q11EdgeS003G034082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G034082F04AtanP6 = N3.frac (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1310f1ca8299631a
  have hBridge2 : q11EdgeS003G034082F04AtanP5 = N3.frac (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fa781c3b8669877
  have hBridge3 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76135226641 : Int) * (76135226641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5796572735676436142881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F04AtanDown ^ 2) = (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanDown) := pow_two q11EdgeS003G034082F04AtanDown
  have hBridge10 : (q11EdgeS003G034082F04AtanDown ^ 2) = N3.frac (5796572735676436142881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6544198273087353531327137447608620118935042017819927332401968967876020194382184247703955757861768751759978401 : Int) * (5796572735676436142881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F04AtanP5 * (q11EdgeS003G034082F04AtanDown ^ 2)) = N3.frac (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F04AtanP5 * (q11EdgeS003G034082F04AtanDown ^ 2)) = q11EdgeS003G034082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F04AtanDown ^ 2) 5 q11EdgeS003G034082F04AtanP5 q11EdgeS003G034082F04AtanP6 q11EdgeS003G034082F04AtanP5_exact hBridge19
def q11EdgeS003G034082F04AtanSeries : QI := ⟨((10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Rat) / (45045 * 2 ^ 520)), ((10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G034082F04AtanShifted : QI := ⟨((10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Rat) / (45045 * 2 ^ 520)), ((10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G034082F04AtanPositive : QI := ⟨((4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G034082F04AtanValue : QI := ⟨((412773733843 : Rat) / 274877906944), ((825547467687 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2b32e1371e9c3081 : q11EdgeS003G034082F04AtanSeries.lo = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e95748b7e2a7086 : q11EdgeS003G034082F04AtanSeries.hi = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanSeries_exact : atser q11EdgeS003G034082F04AtanRatio = q11EdgeS003G034082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082F04AtanRatio q11EdgeS003G034082F04AtanDown q11EdgeS003G034082F04AtanUp q11EdgeS003G034082F04AtanH0 q11EdgeS003G034082F04AtanP6 q11EdgeS003G034082F04AtanSeries
    q11EdgeS003G034082F04AtanDown_exact q11EdgeS003G034082F04AtanUp_exact q11EdgeS003G034082F04AtanH0_exact q11EdgeS003G034082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F04AtanDown = N3.frac (76135226641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082F04AtanUp = N3.frac (38067613321) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082F04AtanH0 = N3.frac (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c491b1831a81b317
  have hBridge7 : q11EdgeS003G034082F04AtanP6 = N3.frac (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1310f1ca8299631a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (76135226641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76135226641 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (76135226641 : Int) * (8933236306315814212106839699115622447241706012856636432189322901472892279071387601282812855448036720338200563265608236770533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (680133970818964214761203086598424162284534352596332474605671726923970366384879116042024299087524647301439234054340942187240919865369653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanH0) = N3.frac (680133970818964214761203086598424162284534352596332474605671726923970366384879116042024299087524647301439234054340942187240919865369653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76135226641 : Int) * (37933921286638969991092563824716581788454632007113570210606314292655924980745081075287984874968531158540760109838390504876309913281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2888107694540112305414630098004554752054806525007844392211177840697036450240520308712970712799909167498371073798957914971420270919403990919121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanP6) = N3.frac (2888107694540112305414630098004554752054806525007844392211177840697036450240520308712970712799909167498371073798957914971420270919403990919121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2888107694540112305414630098004554752054806525007844392211177840697036450240520308712970712799909167498371073798957914971420270919403990919121 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2888107694540112305414630098004554752054806525007844392211177840697036450240520308712970712799909167498371073798957914971420270919403990919121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanP6) / (13 : Rat)) = N3.frac (2888107694540112305414630098004554752054806525007844392211177840697036450240520308712970712799909167498371073798957914971420270919403990919121) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((680133970818964214761203086598424162284534352596332474605671726923970366384879116042024299087524647301439234054340942187240919865369653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2888107694540112305414630098004554752054806525007844392211177840697036450240520308712970712799909167498371073798957914971420270919403990919121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanH0) - ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanP6) / (13 : Rat))) = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((680133970818964214761203086598424162284534352596332474605671726923970366384879116042024299087524647301439234054340942187240919865369653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2888107694540112305414630098004554752054806525007844392211177840697036450240520308712970712799909167498371073798957914971420270919403990919121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10689009735560901745360819638883166908093958852810327125643643179477246669288016683544008608157179825944469336891101464381809319030686101727561229848579261754329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanH0) + ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanP6) / (13 : Rat))) = N3.frac (10689009735560901745360819638883166908093958852810327125643643179477246669288016683544008608157179825944469336891101464381809319030686101727561229848579261754329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38067613321 : Int) * 1099511627776 - (76135226641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G034082F04AtanUp - q11EdgeS003G034082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10689009735560901745360819638883166908093958852810327125643643179477246669288016683544008608157179825944469336891101464381809319030686101727561229848579261754329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanH0) + ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F04AtanUp - q11EdgeS003G034082F04AtanDown)) = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082F04AtanSeries.lo = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b32e1371e9c3081
  have hBridge52 : q11EdgeS003G034082F04AtanSeries.hi = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e95748b7e2a7086
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanH0) - ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanP6) / (13 : Rat))) = q11EdgeS003G034082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanH0) + ((q11EdgeS003G034082F04AtanDown * q11EdgeS003G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F04AtanUp - q11EdgeS003G034082F04AtanDown)) = q11EdgeS003G034082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e67e96c9a04c10e7 : q11EdgeS003G034082F04AtanShifted.lo = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73b8d46e44da6f57 : q11EdgeS003G034082F04AtanShifted.hi = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanShifted_exact : atanS q11EdgeS003G034082F04AtanReduced = q11EdgeS003G034082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082F04AtanReduced q11EdgeS003G034082F04AtanRatio q11EdgeS003G034082F04AtanIndex q11EdgeS003G034082F04AtanSeries q11EdgeS003G034082F04AtanShifted
    q11EdgeS003G034082F04AtanIndex_exact q11EdgeS003G034082F04AtanRatio_exact q11EdgeS003G034082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F04AtanSeries.lo = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b32e1371e9c3081
  have hBridge5 : q11EdgeS003G034082F04AtanSeries.hi = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e95748b7e2a7086
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G034082F04AtanSeries.lo) = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G034082F04AtanSeries.hi) = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G034082F04AtanShifted.lo = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e67e96c9a04c10e7
  have hBridge17 : q11EdgeS003G034082F04AtanShifted.hi = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73b8d46e44da6f57
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G034082F04AtanSeries.lo) = q11EdgeS003G034082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G034082F04AtanSeries.hi) = q11EdgeS003G034082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G034082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_47ed3eef6ac5528a : q11EdgeS003G034082F04AtanPositive.lo = N3.frac (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48d35a14d4539b22 : q11EdgeS003G034082F04AtanPositive.hi = N3.frac (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F04AtanPositive_exact : atanP q11EdgeS003G034082F04AtanMagnitude = q11EdgeS003G034082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082F04AtanMagnitude q11EdgeS003G034082F04AtanReduced q11EdgeS003G034082F04AtanShifted q11EdgeS003G034082F04AtanPositive
    q11EdgeS003G034082F04AtanReduced_exact q11EdgeS003G034082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F04AtanMagnitude = N3.frac (8884124582674509372829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (8884124582674509372829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8268947060649509372828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082F04AtanShifted.lo = N3.frac (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e67e96c9a04c10e7
  have hBridge24 : q11EdgeS003G034082F04AtanShifted.hi = N3.frac (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73b8d46e44da6f57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10689009735701520908809803508945750955309992029052772728979986804967697394534341553519144950515499014356964332731995868494173080359011555792034770660201102732249 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F04AtanShifted.hi) = N3.frac (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10689009735560881730774496475904890384707379681245895385834424875115608645825580653081408441351440445057429633520570700670267892252335349785083758378922192245799 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F04AtanShifted.lo) = N3.frac (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082F04AtanPositive.lo = N3.frac (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47ed3eef6ac5528a
  have hBridge46 : q11EdgeS003G034082F04AtanPositive.hi = N3.frac (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48d35a14d4539b22
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F04AtanShifted.hi) = q11EdgeS003G034082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F04AtanShifted.lo) = q11EdgeS003G034082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082F04AtanValue_exact : atanI q11EdgeS003G034082F04AtanArgument = q11EdgeS003G034082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082F04AtanArgument q11EdgeS003G034082F04AtanMagnitude q11EdgeS003G034082F04AtanPositive q11EdgeS003G034082F04AtanValue
    q11EdgeS003G034082F04AtanMagnitude_exact q11EdgeS003G034082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F04AtanArgument = N3.frac (8884124582674509372829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (8884124582674509372829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8884124582674509372829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F04AtanPositive.lo = N3.frac (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47ed3eef6ac5528a
  have hBridge10 : q11EdgeS003G034082F04AtanPositive.hi = N3.frac (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48d35a14d4539b22
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1651094935372 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1167942107967499312156081771118972635525720817637651403907786269322499102407854510040004064402831775651471728626548161915823553253258747388554745919558006720112748749737951232 rfl
  have hInt13 : (4428397914637001407234641113479235259407470271949044523137233841033229153750027382799874705345879970176085892910828632254578247412491395205382493541761023215670384062395999307 : Int) * 1099511627776 < ((1651094935372 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1781055490686134898538800826753011440706252001642545664937710924195307834773116796454333961773575279525762085103970706056380273168929403213188924585710831679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G034082F04AtanPositive.lo) = N3.frac (1651094935372) 1099511627776 := root129_rdn_cert (1651094935372 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1651094935374 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1168361860477153001034129931947142029869836564304309793706752090167328345438901065917677294944697672124606143243868417985497812295957197421476630618396157625878453218101428223 rfl
  have hInt17 : (4428397914639683886688841267965744942198817997846708225850729404780434444146225558549372471667146661602729005985043819687750205744042934514553338805335566234732302182988749749 : Int) * 1099511627776 ≤ (1651094935374 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1780635738176481209660752665924842046362136254975887275138745103350478591742070240576660731231709383052627670486650449986706014126230953180267039886872680774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G034082F04AtanPositive.hi) = N3.frac (1651094935374) 1099511627776 := root129_rup_cert (1651094935374 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082F04AtanValue.lo = N3.frac (412773733843) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G034082F04AtanValue.hi = N3.frac (825547467687) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651094935372 : Int) * 274877906944 = (412773733843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082F04AtanPositive.lo) = q11EdgeS003G034082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651094935374 : Int) * 549755813888 = (825547467687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082F04AtanPositive.hi) = q11EdgeS003G034082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082F04 : EV := ⟨⟨((7636476188649 : Rat) / 1099511627776), ((3818238094667 : Rat) / 549755813888)⟩, ⟨((2109262345627 : Rat) / 1099511627776), ((4218524691455 : Rat) / 2199023255552)⟩, ⟨((412773733843 : Rat) / 274877906944), ((825547467687 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G034082F04AtU_exact : edge q11EdgeS003G034082F04U q11EdgeS003G034082Y = q11EdgeS003G034082F04 := by
  refine q11Edge082_exact q11EdgeS003G034082F04U q11EdgeS003G034082Y q11EdgeS003G034082F04LogArgument q11EdgeS003G034082F04AtanArgument q11EdgeS003G034082F04LogValue q11EdgeS003G034082F04AtanValue q11EdgeS003G034082F04
    q11EdgeS003G034082F04LogArgument_exact q11EdgeS003G034082F04AtanArgument_exact q11EdgeS003G034082F04LogValue_exact q11EdgeS003G034082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F04U = N3.frac (8884124582674509372829) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (8884124582674509372829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8884124582674509372829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082F04LogValue.lo = N3.frac (2109262345627) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G034082F04LogValue.hi = N3.frac (4218524691455) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2109262345627 : Int) * (1099511627776 : Int) = (2109262345627 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.lo) = N3.frac (2109262345627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4218524691455 : Int) * (2199023255552 : Int) = (4218524691455 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.hi) = N3.frac (4218524691455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082F04AtanValue.lo = N3.frac (412773733843) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G034082F04AtanValue.hi = N3.frac (825547467687) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2109262345627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1009750717851 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.lo) - (1 : Rat)) = N3.frac (1009750717851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8884124582674509372829 : Int) * (1009750717851 : Int) * (1437867027632551953676348948480000 : Int) = (8970751174833301636693310544670479 : Int) * 1307732443485794605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.lo) - (1 : Rat))) = N3.frac (8970751174833301636693310544670479) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (412773733843 : Int) * (1123333615337931213809647616 : Int) = (793528508570448813725234375 : Int) * 261546488697158921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.lo) = N3.frac (793528508570448813725234375) (1123333615337931213809647616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (84580413390150114922138173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8970751174833301636693310544670479 : Int) * 1123333615337931213809647616 + (793528508570448813725234375 : Int) * 1437867027632551953676348948480000) * (84580413390150114922138173440000 : Int) = (587439274459028006956565326157087 : Int) * 1437867027632551953676348948480000 * 1123333615337931213809647616 := rfl
  have hBridge57 : ((q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.lo)) = N3.frac (587439274459028006956565326157087) (84580413390150114922138173440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4218524691455 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2019501435903 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.hi) - (1 : Rat)) = N3.frac (2019501435903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8884124582674509372829 : Int) * (2019501435903 : Int) * (2875734055265103907352697896960000 : Int) = (17941502351452312314504197473279587 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.hi) - (1 : Rat))) = N3.frac (17941502351452312314504197473279587) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (825547467687 : Int) * (2246667230675862427619295232 : Int) = (1587057017142820057206796875 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.hi) = N3.frac (1587057017142820057206796875) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17941502351452312314504197473279587 : Int) * 2246667230675862427619295232 + (1587057017142820057206796875 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (19972935333395121987728897473279587 : Int) * 2875734055265103907352697896960000 * 2246667230675862427619295232 := rfl
  have hBridge77 : ((q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.hi)) = N3.frac (19972935333395121987728897473279587) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (84580413390150114922138173440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7636476188649 : Int) * 84580413390150114922138173440000 ≤ (587439274459028006956565326157087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27911109007133388217356765888512 rfl
  have hInt80 : (587439274459028006956565326157087 : Int) * 1099511627776 < ((7636476188649 : Int)+1) * 84580413390150114922138173440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56669304383016726704781407551487 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.lo))) = N3.frac (7636476188649) 1099511627776 := root129_rdn_cert (7636476188649 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7636476189334 : Int)-1) * 2875734055265103907352697896960000 < (19972935333395121987728897473279587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60317792869642045588282395328511 rfl
  have hInt84 : (19972935333395121987728897473279587 : Int) * 1099511627776 ≤ (7636476189334 : Int) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2815416262395461861764415501631488 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.hi))) = N3.frac (7636476189334) 1099511627776 := root129_rup_cert (7636476189334 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082F04.g.lo = N3.frac (7636476188649) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7636476188649 : Int) * 1099511627776 = (7636476188649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.lo))) = q11EdgeS003G034082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082F04.g.hi = N3.frac (3818238094667) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7636476189334 : Int) * 549755813888 = (3818238094667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F04AtanValue.hi))) = q11EdgeS003G034082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082F04.l.lo = N3.frac (2109262345627) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2109262345627 : Int) * 1099511627776 = (2109262345627 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.lo) = q11EdgeS003G034082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082F04.l.hi = N3.frac (4218524691455) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4218524691455 : Int) * 2199023255552 = (4218524691455 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F04LogValue.hi) = q11EdgeS003G034082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082F04.a.lo = N3.frac (412773733843) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412773733843 : Int) * 274877906944 = (412773733843 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G034082F04AtanValue.lo = q11EdgeS003G034082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082F04.a.hi = N3.frac (825547467687) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825547467687 : Int) * 549755813888 = (825547467687 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G034082F04AtanValue.hi = q11EdgeS003G034082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082F04_exact : edge (q11EdgeS003G034082X + frequencyEdge 4) q11EdgeS003G034082Y = q11EdgeS003G034082F04 := by
  rw [q11EdgeS003G034082F04U_exact]
  exact q11EdgeS003G034082F04AtU_exact

end Li2Lean.P0.Q11Data
end
