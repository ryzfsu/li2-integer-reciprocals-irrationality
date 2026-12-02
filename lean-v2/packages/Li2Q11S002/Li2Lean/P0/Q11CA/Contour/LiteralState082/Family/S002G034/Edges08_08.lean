/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082P08U : Rat := ((357982905687298088911 : Rat) / 314922578426440445000)
def q11EdgeS002G034082P08LogArgument : Rat := ((132121836866226063918651045930712861165921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082P08AtanArgument : Rat := ((51140415098185441273 : Rat) / 9001219987500000000)
theorem q11EdgeS002G034082P08U_exact : q11EdgeS002G034082X - pinnedEdge 8 = q11EdgeS002G034082P08U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (40 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (357982905687298088911 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 8) = N3.frac (357982905687298088911) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P08U = N3.frac (357982905687298088911) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (357982905687298088911 : Int) * 314922578426440445000 = (357982905687298088911 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 8) = q11EdgeS002G034082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P08LogArgument_exact : q11EdgeS002G034082P08U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P08LogArgument := by
  have hBridge1 : q11EdgeS002G034082P08U = N3.frac (357982905687298088911) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357982905687298088911 : Int) * (357982905687298088911 : Int) * (99176230402757532787585873131798025000000 : Int) = (128151760764320958410994795930712861165921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082P08U * q11EdgeS002G034082P08U) = N3.frac (128151760764320958410994795930712861165921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08U ^ 2) = (q11EdgeS002G034082P08U * q11EdgeS002G034082P08U) := pow_two q11EdgeS002G034082P08U
  have hBridge8 : (q11EdgeS002G034082P08U ^ 2) = N3.frac (128151760764320958410994795930712861165921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((128151760764320958410994795930712861165921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (132121836866226063918651045930712861165921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P08U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P08LogArgument = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132121836866226063918651045930712861165921 : Int) * 99176230402757532787585873131798025000000 = (132121836866226063918651045930712861165921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082P08U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P08AtanArgument_exact : q11EdgeS002G034082P08U / q11EdgeS002G034082Y = q11EdgeS002G034082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P08U = N3.frac (357982905687298088911) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9001219987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357982905687298088911 : Int) * 62984515685288089 * (9001219987500000000 : Int) = (51140415098185441273 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P08U / q11EdgeS002G034082Y) = N3.frac (51140415098185441273) (9001219987500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P08AtanArgument = N3.frac (51140415098185441273) (9001219987500000000) := rfl
  have hInt10 : (9001219987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9001219987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51140415098185441273 : Int) * 9001219987500000000 = (51140415098185441273 : Int) * 9001219987500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P08U / q11EdgeS002G034082Y) = q11EdgeS002G034082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P08LogK : Int := 0
def q11EdgeS002G034082P08LogDown : Rat := ((1464761216751 : Rat) / 1099511627776)
def q11EdgeS002G034082P08LogUp : Rat := ((91547576047 : Rat) / 68719476736)
def q11EdgeS002G034082P08LogY : Rat := ((365249588975 : Rat) / 2564272844527)
theorem q11EdgeS002G034082P08LogK_exact : logRed q11EdgeS002G034082P08LogArgument = q11EdgeS002G034082P08LogK := by
  have hBridge1 : q11EdgeS002G034082P08LogArgument = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1548231570855912255799434034389375352481 : Int) * 132121836866226063918651045930712861165921 + (-2062542589137147014743684961530650935440 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P08LogArgument.num = (132121836866226063918651045930712861165921 : Int) ∧ q11EdgeS002G034082P08LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (1548231570855912255799434034389375352481) (-2062542589137147014743684961530650935440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 132121836866226063918651045930712861165921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (132121836866226063918651045930712861165921 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 132121836866226063918651045930712861165921 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132121836866226063918651045930712861165921 : Int) * 1 * (99176230402757532787585873131798025000000 : Int) = (132121836866226063918651045930712861165921 : Int) * 99176230402757532787585873131798025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P08LogArgument / pow2z (0 : Int)) = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (132121836866226063918651045930712861165921 : Int) * 3 ≤ (4 : Int) * 99176230402757532787585873131798025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339411012351939394390354735053516502237 rfl
  have hBridge42 : (q11EdgeS002G034082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt45 : (2 : Int) * 99176230402757532787585873131798025000000 ≤ (132121836866226063918651045930712861165921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198013049793163126180781391528542533497763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 132121836866226063918651045930712861165921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G034082P08LogDown_exact : rdn (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK) = q11EdgeS002G034082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogArgument = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132121836866226063918651045930712861165921 : Int) * 1 * (99176230402757532787585873131798025000000 : Int) = (132121836866226063918651045930712861165921 : Int) * 99176230402757532787585873131798025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK) = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99176230402757532787585873131798025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464761216751 : Int) * 99176230402757532787585873131798025000000 ≤ (132121836866226063918651045930712861165921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18703785618372400971844805221379153221696 rfl
  have hInt18 : (132121836866226063918651045930712861165921 : Int) * 1099511627776 < ((1464761216751 : Int)+1) * 99176230402757532787585873131798025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80472444784385131815741067910418871778303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK)) = N3.frac (1464761216751) 1099511627776 := root129_rdn_cert (1464761216751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P08LogDown = N3.frac (1464761216751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464761216751 : Int) * 1099511627776 = (1464761216751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK)) = q11EdgeS002G034082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P08LogUp_exact : rup (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK) = q11EdgeS002G034082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogArgument = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132121836866226063918651045930712861165921 : Int) * 1 * (99176230402757532787585873131798025000000 : Int) = (132121836866226063918651045930712861165921 : Int) * 99176230402757532787585873131798025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK) = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99176230402757532787585873131798025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464761216752 : Int)-1) * 99176230402757532787585873131798025000000 < (132121836866226063918651045930712861165921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18703785618372400971844805221379153221695 rfl
  have hInt18 : (132121836866226063918651045930712861165921 : Int) * 1099511627776 ≤ (1464761216752 : Int) * 99176230402757532787585873131798025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80472444784385131815741067910418871778304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK)) = N3.frac (1464761216752) 1099511627776 := root129_rup_cert (1464761216752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P08LogUp = N3.frac (91547576047) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464761216752 : Int) * 68719476736 = (91547576047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P08LogArgument / pow2z q11EdgeS002G034082P08LogK)) = q11EdgeS002G034082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P08LogY_exact : logCoordinate q11EdgeS002G034082P08LogDown = q11EdgeS002G034082P08LogY := by
  have hBridge1 : q11EdgeS002G034082P08LogDown = N3.frac (1464761216751) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1464761216751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (365249588975 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P08LogDown - (1 : Rat)) = N3.frac (365249588975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1464761216751 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2564272844527 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P08LogDown + (1 : Rat)) = N3.frac (2564272844527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365249588975 : Int) * 1099511627776 * (2564272844527 : Int) = (365249588975 : Int) * 1099511627776 * (2564272844527 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P08LogDown - (1 : Rat)) / (q11EdgeS002G034082P08LogDown + (1 : Rat))) = N3.frac (365249588975) (2564272844527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P08LogDown = ((q11EdgeS002G034082P08LogDown - (1 : Rat)) / (q11EdgeS002G034082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P08LogDown = N3.frac (365249588975) (2564272844527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt23 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365249588975 : Int) * 2564272844527 = (365249588975 : Int) * 2564272844527 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P08LogDown = q11EdgeS002G034082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P08LogH0 : Rat := ((8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132 : Rat) / 8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757)
def q11EdgeS002G034082P08LogH1 : Rat := ((437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111 : Rat) / 1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333)
def q11EdgeS002G034082P08LogH2 : Rat := ((199924810897128730488615099429295027849935629655570498336445253392042833062752 : Rat) / 985118870651977060435648585296845033712999522805546835680368062414449845329385)
def q11EdgeS002G034082P08LogH3 : Rat := ((4349143694104198456906498856824283621474547587306159 : Rat) / 29963336220793552079446555367969243941898992993370613)
def q11EdgeS002G034082P08LogH4 : Rat := ((73531112793182169026346644 : Rat) / 650974026896680599471519171)
def q11EdgeS002G034082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P08LogP1 : Rat := ((133407262246406441550625 : Rat) / 6575495221178591913853729)
def q11EdgeS002G034082P08LogP2 : Rat := ((17797497620081461473579965715141574454437890625 : Rat) / 43237137403742499393140772536752155760316007205441)
def q11EdgeS002G034082P08LogP3 : Rat := ((2374315432332002049218778742951718994995726531691105468428379150390625 : Rat) / 284305590375750955392683574400243876973448635730316547093901316714126939489)
def q11EdgeS002G034082P08LogP4 : Rat := ((316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625 : Rat) / 1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481)
def q11EdgeS002G034082P08LogP5 : Rat := ((42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625 : Rat) / 12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649)
def q11EdgeS002G034082P08LogP6 : Rat := ((5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625 : Rat) / 80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121)
theorem q11EdgeS002G034082P08LogH6_exact : hsum (q11EdgeS002G034082P08LogY ^ 2) 6 0 = q11EdgeS002G034082P08LogH6 := by
  have hBridge1 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt2 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge6 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge8 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P08LogH5_exact : hsum (q11EdgeS002G034082P08LogY ^ 2) 5 1 = q11EdgeS002G034082P08LogH5 := by
  have hBridge1 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt2 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge6 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge8 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133407262246406441550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6575495221178591913853729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH6)) = q11EdgeS002G034082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 5 0 q11EdgeS002G034082P08LogH6 q11EdgeS002G034082P08LogH5 q11EdgeS002G034082P08LogH6_exact hBridge32
theorem q11EdgeS002G034082P08LogH4_exact : hsum (q11EdgeS002G034082P08LogY ^ 2) 4 2 = q11EdgeS002G034082P08LogH4 := by
  have hBridge1 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt2 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge6 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge8 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogH4 = N3.frac (73531112793182169026346644) (650974026896680599471519171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72330447432964511052391019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133407262246406441550625 : Int) * (1 : Int) * (72330447432964511052391019 : Int) = (133407262246406441550625 : Int) * 6575495221178591913853729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH5) = N3.frac (133407262246406441550625) (72330447432964511052391019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72330447432964511052391019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650974026896680599471519171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72330447432964511052391019 + (133407262246406441550625 : Int) * 9) * (650974026896680599471519171 : Int) = (73531112793182169026346644 : Int) * 9 * 72330447432964511052391019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH5)) = N3.frac (73531112793182169026346644) (650974026896680599471519171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650974026896680599471519171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650974026896680599471519171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73531112793182169026346644 : Int) * 650974026896680599471519171 = (73531112793182169026346644 : Int) * 650974026896680599471519171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH5)) = q11EdgeS002G034082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 4 1 q11EdgeS002G034082P08LogH5 q11EdgeS002G034082P08LogH4 q11EdgeS002G034082P08LogH5_exact hBridge32
theorem q11EdgeS002G034082P08LogH3_exact : hsum (q11EdgeS002G034082P08LogY ^ 2) 3 3 = q11EdgeS002G034082P08LogH3 := by
  have hBridge1 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt2 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge6 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge8 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogH3 = N3.frac (4349143694104198456906498856824283621474547587306159) (29963336220793552079446555367969243941898992993370613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P08LogH4 = N3.frac (73531112793182169026346644) (650974026896680599471519171) := rfl
  have hInt19 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650974026896680599471519171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4280476602970507439920936481138463420271284713338659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133407262246406441550625 : Int) * (73531112793182169026346644 : Int) * (4280476602970507439920936481138463420271284713338659 : Int) = (9809584447670145283651767955117171600466124852500 : Int) * 6575495221178591913853729 * 650974026896680599471519171 := rfl
  have hBridge23 : ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH4) = N3.frac (9809584447670145283651767955117171600466124852500) (4280476602970507439920936481138463420271284713338659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4280476602970507439920936481138463420271284713338659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29963336220793552079446555367969243941898992993370613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4280476602970507439920936481138463420271284713338659 + (9809584447670145283651767955117171600466124852500 : Int) * 7) * (29963336220793552079446555367969243941898992993370613 : Int) = (4349143694104198456906498856824283621474547587306159 : Int) * 7 * 4280476602970507439920936481138463420271284713338659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH4)) = N3.frac (4349143694104198456906498856824283621474547587306159) (29963336220793552079446555367969243941898992993370613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29963336220793552079446555367969243941898992993370613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29963336220793552079446555367969243941898992993370613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4349143694104198456906498856824283621474547587306159 : Int) * 29963336220793552079446555367969243941898992993370613 = (4349143694104198456906498856824283621474547587306159 : Int) * 29963336220793552079446555367969243941898992993370613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH4)) = q11EdgeS002G034082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 3 2 q11EdgeS002G034082P08LogH4 q11EdgeS002G034082P08LogH3 q11EdgeS002G034082P08LogH4_exact hBridge32
theorem q11EdgeS002G034082P08LogH2_exact : hsum (q11EdgeS002G034082P08LogY ^ 2) 2 4 = q11EdgeS002G034082P08LogH2 := by
  have hBridge1 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt2 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge6 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge8 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogH2 = N3.frac (199924810897128730488615099429295027849935629655570498336445253392042833062752) (985118870651977060435648585296845033712999522805546835680368062414449845329385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P08LogH3 = N3.frac (4349143694104198456906498856824283621474547587306159) (29963336220793552079446555367969243941898992993370613) := rfl
  have hInt19 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29963336220793552079446555367969243941898992993370613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197023774130395412087129717059369006742599904561109367136073612482889969065877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133407262246406441550625 : Int) * (4349143694104198456906498856824283621474547587306159 : Int) * (197023774130395412087129717059369006742599904561109367136073612482889969065877 : Int) = (580207353346663680297076473985204221467145018892226240074328181830572799375 : Int) * 6575495221178591913853729 * 29963336220793552079446555367969243941898992993370613 := rfl
  have hBridge23 : ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH3) = N3.frac (580207353346663680297076473985204221467145018892226240074328181830572799375) (197023774130395412087129717059369006742599904561109367136073612482889969065877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197023774130395412087129717059369006742599904561109367136073612482889969065877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (985118870651977060435648585296845033712999522805546835680368062414449845329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197023774130395412087129717059369006742599904561109367136073612482889969065877 + (580207353346663680297076473985204221467145018892226240074328181830572799375 : Int) * 5) * (985118870651977060435648585296845033712999522805546835680368062414449845329385 : Int) = (199924810897128730488615099429295027849935629655570498336445253392042833062752 : Int) * 5 * 197023774130395412087129717059369006742599904561109367136073612482889969065877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH3)) = N3.frac (199924810897128730488615099429295027849935629655570498336445253392042833062752) (985118870651977060435648585296845033712999522805546835680368062414449845329385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (985118870651977060435648585296845033712999522805546835680368062414449845329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (985118870651977060435648585296845033712999522805546835680368062414449845329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199924810897128730488615099429295027849935629655570498336445253392042833062752 : Int) * 985118870651977060435648585296845033712999522805546835680368062414449845329385 = (199924810897128730488615099429295027849935629655570498336445253392042833062752 : Int) * 985118870651977060435648585296845033712999522805546835680368062414449845329385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH3)) = q11EdgeS002G034082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 2 3 q11EdgeS002G034082P08LogH3 q11EdgeS002G034082P08LogH2 q11EdgeS002G034082P08LogH3_exact hBridge32
theorem q11EdgeS002G034082P08LogH1_exact : hsum (q11EdgeS002G034082P08LogY ^ 2) 1 5 = q11EdgeS002G034082P08LogH1 := by
  have hBridge1 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt2 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge6 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge8 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogH1 = N3.frac (437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111) (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P08LogH2 = N3.frac (199924810897128730488615099429295027849935629655570498336445253392042833062752) (985118870651977060435648585296845033712999522805546835680368062414449845329385) := rfl
  have hInt19 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (985118870651977060435648585296845033712999522805546835680368062414449845329385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133407262246406441550625 : Int) * (199924810897128730488615099429295027849935629655570498336445253392042833062752 : Int) * (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) = (5334284335383293765373033837099871430040213460669951704686940893341409614361287673713486988161964000 : Int) * 6575495221178591913853729 * 985118870651977060435648585296845033712999522805546835680368062414449845329385 := rfl
  have hBridge23 : ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH2) = N3.frac (5334284335383293765373033837099871430040213460669951704686940893341409614361287673713486988161964000) (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 + (5334284335383293765373033837099871430040213460669951704686940893341409614361287673713486988161964000 : Int) * 3) * (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) = (437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111 : Int) * 3 * 1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH2)) = N3.frac (437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111) (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111 : Int) * 1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 = (437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111 : Int) * 1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH2)) = q11EdgeS002G034082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 1 4 q11EdgeS002G034082P08LogH2 q11EdgeS002G034082P08LogH1 q11EdgeS002G034082P08LogH2_exact hBridge32
theorem q11EdgeS002G034082P08LogH0_exact : hsum (q11EdgeS002G034082P08LogY ^ 2) 0 6 = q11EdgeS002G034082P08LogH0 := by
  have hBridge1 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt2 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge6 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge8 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P08LogH0 = N3.frac (8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132) (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P08LogH1 = N3.frac (437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111) (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333) := rfl
  have hInt19 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133407262246406441550625 : Int) * (437177246086378399070666109799298285005372567213696486494062113155191740454149633050116142605942999111 : Int) * (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) = (58322619516807247251007311245108403327108250895706355509436313287216351990305767577500890215961635473866024964205037836494375 : Int) * 6575495221178591913853729 * 1295528885252985315915879227886595240725997061259079604368125516785550992519365036129207966853343105333 := rfl
  have hBridge23 : ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH1) = N3.frac (58322619516807247251007311245108403327108250895706355509436313287216351990305767577500890215961635473866024964205037836494375) (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 + (58322619516807247251007311245108403327108250895706355509436313287216351990305767577500890215961635473866024964205037836494375 : Int) * 1) * (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) = (8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132 : Int) * 1 * 8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH1)) = N3.frac (8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132) (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132 : Int) * 8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 = (8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132 : Int) * 8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P08LogY ^ 2) * q11EdgeS002G034082P08LogH1)) = q11EdgeS002G034082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 0 5 q11EdgeS002G034082P08LogH1 q11EdgeS002G034082P08LogH0 q11EdgeS002G034082P08LogH1_exact hBridge32
theorem q11EdgeS002G034082P08LogP0_exact : (q11EdgeS002G034082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P08LogP0 := by
  have hBridge1 : q11EdgeS002G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P08LogP1_exact : (q11EdgeS002G034082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P08LogP1 := by
  have hBridge1 : q11EdgeS002G034082P08LogP1 = N3.frac (133407262246406441550625) (6575495221178591913853729) := rfl
  have hBridge2 : q11EdgeS002G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt4 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge8 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge10 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133407262246406441550625 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 1 * 6575495221178591913853729 := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogP0 * (q11EdgeS002G034082P08LogY ^ 2)) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133407262246406441550625 : Int) * 6575495221178591913853729 = (133407262246406441550625 : Int) * 6575495221178591913853729 := rfl
  have hBridge19 : (q11EdgeS002G034082P08LogP0 * (q11EdgeS002G034082P08LogY ^ 2)) = q11EdgeS002G034082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 0 q11EdgeS002G034082P08LogP0 q11EdgeS002G034082P08LogP1 q11EdgeS002G034082P08LogP0_exact hBridge19
theorem q11EdgeS002G034082P08LogP2_exact : (q11EdgeS002G034082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P08LogP2 := by
  have hBridge1 : q11EdgeS002G034082P08LogP2 = N3.frac (17797497620081461473579965715141574454437890625) (43237137403742499393140772536752155760316007205441) := rfl
  have hBridge2 : q11EdgeS002G034082P08LogP1 = N3.frac (133407262246406441550625) (6575495221178591913853729) := rfl
  have hBridge3 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt4 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge8 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge10 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge9.trans hBridge8
  have hInt11 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43237137403742499393140772536752155760316007205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133407262246406441550625 : Int) * (133407262246406441550625 : Int) * (43237137403742499393140772536752155760316007205441 : Int) = (17797497620081461473579965715141574454437890625 : Int) * 6575495221178591913853729 * 6575495221178591913853729 := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogP1 * (q11EdgeS002G034082P08LogY ^ 2)) = N3.frac (17797497620081461473579965715141574454437890625) (43237137403742499393140772536752155760316007205441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43237137403742499393140772536752155760316007205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43237137403742499393140772536752155760316007205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17797497620081461473579965715141574454437890625 : Int) * 43237137403742499393140772536752155760316007205441 = (17797497620081461473579965715141574454437890625 : Int) * 43237137403742499393140772536752155760316007205441 := rfl
  have hBridge19 : (q11EdgeS002G034082P08LogP1 * (q11EdgeS002G034082P08LogY ^ 2)) = q11EdgeS002G034082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 1 q11EdgeS002G034082P08LogP1 q11EdgeS002G034082P08LogP2 q11EdgeS002G034082P08LogP1_exact hBridge19
theorem q11EdgeS002G034082P08LogP3_exact : (q11EdgeS002G034082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P08LogP3 := by
  have hBridge1 : q11EdgeS002G034082P08LogP3 = N3.frac (2374315432332002049218778742951718994995726531691105468428379150390625) (284305590375750955392683574400243876973448635730316547093901316714126939489) := rfl
  have hBridge2 : q11EdgeS002G034082P08LogP2 = N3.frac (17797497620081461473579965715141574454437890625) (43237137403742499393140772536752155760316007205441) := rfl
  have hBridge3 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt4 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge8 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge10 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge9.trans hBridge8
  have hInt11 : (43237137403742499393140772536752155760316007205441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284305590375750955392683574400243876973448635730316547093901316714126939489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17797497620081461473579965715141574454437890625 : Int) * (133407262246406441550625 : Int) * (284305590375750955392683574400243876973448635730316547093901316714126939489 : Int) = (2374315432332002049218778742951718994995726531691105468428379150390625 : Int) * 43237137403742499393140772536752155760316007205441 * 6575495221178591913853729 := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogP2 * (q11EdgeS002G034082P08LogY ^ 2)) = N3.frac (2374315432332002049218778742951718994995726531691105468428379150390625) (284305590375750955392683574400243876973448635730316547093901316714126939489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284305590375750955392683574400243876973448635730316547093901316714126939489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284305590375750955392683574400243876973448635730316547093901316714126939489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2374315432332002049218778742951718994995726531691105468428379150390625 : Int) * 284305590375750955392683574400243876973448635730316547093901316714126939489 = (2374315432332002049218778742951718994995726531691105468428379150390625 : Int) * 284305590375750955392683574400243876973448635730316547093901316714126939489 := rfl
  have hBridge19 : (q11EdgeS002G034082P08LogP2 * (q11EdgeS002G034082P08LogY ^ 2)) = q11EdgeS002G034082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 2 q11EdgeS002G034082P08LogP2 q11EdgeS002G034082P08LogP3 q11EdgeS002G034082P08LogP2_exact hBridge19
theorem q11EdgeS002G034082P08LogP4_exact : (q11EdgeS002G034082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P08LogP4 := by
  have hBridge1 : q11EdgeS002G034082P08LogP4 = N3.frac (316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625) (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481) := rfl
  have hBridge2 : q11EdgeS002G034082P08LogP3 = N3.frac (2374315432332002049218778742951718994995726531691105468428379150390625) (284305590375750955392683574400243876973448635730316547093901316714126939489) := rfl
  have hBridge3 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt4 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge8 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge10 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge9.trans hBridge8
  have hInt11 : (284305590375750955392683574400243876973448635730316547093901316714126939489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2374315432332002049218778742951718994995726531691105468428379150390625 : Int) * (133407262246406441550625 : Int) * (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 : Int) = (316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625 : Int) * 284305590375750955392683574400243876973448635730316547093901316714126939489 * 6575495221178591913853729 := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogP3 * (q11EdgeS002G034082P08LogY ^ 2)) = N3.frac (316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625) (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625 : Int) * 1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 = (316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625 : Int) * 1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 := rfl
  have hBridge19 : (q11EdgeS002G034082P08LogP3 * (q11EdgeS002G034082P08LogY ^ 2)) = q11EdgeS002G034082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 3 q11EdgeS002G034082P08LogP3 q11EdgeS002G034082P08LogP4 q11EdgeS002G034082P08LogP3_exact hBridge19
theorem q11EdgeS002G034082P08LogP5_exact : (q11EdgeS002G034082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P08LogP5 := by
  have hBridge1 : q11EdgeS002G034082P08LogP5 = N3.frac (42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625) (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649) := rfl
  have hBridge2 : q11EdgeS002G034082P08LogP4 = N3.frac (316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625) (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481) := rfl
  have hBridge3 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt4 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge8 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge10 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge9.trans hBridge8
  have hInt11 : (1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316750921536805285164328901361505358084048536020450666799058436894989230118483935699462890625 : Int) * (133407262246406441550625 : Int) * (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 : Int) = (42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625 : Int) * 1869450050870108680975294701135058067425681185078036947140152260873810956016399763534210630380004481 * 6575495221178591913853729 := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogP4 * (q11EdgeS002G034082P08LogY ^ 2)) = N3.frac (42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625) (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625 : Int) * 12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 = (42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625 : Int) * 12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 := rfl
  have hBridge19 : (q11EdgeS002G034082P08LogP4 * (q11EdgeS002G034082P08LogY ^ 2)) = q11EdgeS002G034082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 4 q11EdgeS002G034082P08LogP4 q11EdgeS002G034082P08LogP5 q11EdgeS002G034082P08LogP4_exact hBridge19
theorem q11EdgeS002G034082P08LogP6_exact : (q11EdgeS002G034082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P08LogP6 := by
  have hBridge1 : q11EdgeS002G034082P08LogP6 = N3.frac (5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625) (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121) := rfl
  have hBridge2 : q11EdgeS002G034082P08LogP5 = N3.frac (42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625) (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649) := rfl
  have hBridge3 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hInt4 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge8 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge10 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge9.trans hBridge8
  have hInt11 : (12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42256873256251492754667755796642296901859672065696565890825467412453794702143816194778478854254432334995269775390625 : Int) * (133407262246406441550625 : Int) * (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 : Int) = (5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625 : Int) * 12292559875728475185942507672712769198429893066683215834997953853718016301569021842503597516882364149920884325474052998559649 * 6575495221178591913853729 := rfl
  have hBridge15 : (q11EdgeS002G034082P08LogP5 * (q11EdgeS002G034082P08LogY ^ 2)) = N3.frac (5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625) (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625 : Int) * 80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 = (5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625 : Int) * 80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 := rfl
  have hBridge19 : (q11EdgeS002G034082P08LogP5 * (q11EdgeS002G034082P08LogY ^ 2)) = q11EdgeS002G034082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08LogY ^ 2) 5 q11EdgeS002G034082P08LogP5 q11EdgeS002G034082P08LogP6 q11EdgeS002G034082P08LogP5_exact hBridge19
def q11EdgeS002G034082P08LogPositive : QI := ⟨((157684332935 : Rat) / 549755813888), ((78842166479 : Rat) / 274877906944)⟩
theorem q11EdgeS002G034082P08LogPositive_exact : logPos q11EdgeS002G034082P08LogArgument q11EdgeS002G034082P08LogK = q11EdgeS002G034082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P08LogArgument q11EdgeS002G034082P08LogK q11EdgeS002G034082P08LogDown q11EdgeS002G034082P08LogUp q11EdgeS002G034082P08LogY q11EdgeS002G034082P08LogH0 q11EdgeS002G034082P08LogP6 q11EdgeS002G034082P08LogPositive
    q11EdgeS002G034082P08LogDown_exact q11EdgeS002G034082P08LogUp_exact q11EdgeS002G034082P08LogY_exact q11EdgeS002G034082P08LogH0_exact q11EdgeS002G034082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P08LogDown = N3.frac (1464761216751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P08LogUp = N3.frac (91547576047) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G034082P08LogY = N3.frac (365249588975) (2564272844527) := rfl
  have hBridge7 : q11EdgeS002G034082P08LogH0 = N3.frac (8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132) (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757) := rfl
  have hBridge8 : q11EdgeS002G034082P08LogP6 = N3.frac (5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625) (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1464761216751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464761216750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2564272844527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2564272844526 rfl
  have hInt15 : (0 : Int) * 2564272844527 ≤ (365249588975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365249588975 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G034082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365249588975 : Int) * (8577066613396640551109165128435057457839024146107174929163018333913801648977637904432493969415439991369038862517723765838331132 : Int) * (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 : Int) = (3132770055154318189938440043516307821456211961080745989175217187232405355368759473560348752963155677866318992075400139125039592262946469700 : Int) * 2564272844527 * 8518743993879833303858157817189949054511915895211468573653582020626585296987332136854993079199478355895172837553518728001836757 := rfl
  have hBridge21 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0) = N3.frac (3132770055154318189938440043516307821456211961080745989175217187232405355368759473560348752963155677866318992075400139125039592262946469700) (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3132770055154318189938440043516307821456211961080745989175217187232405355368759473560348752963155677866318992075400139125039592262946469700 : Int) * (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 : Int) = (6265540110308636379876880087032615642912423922161491978350434374464810710737518947120697505926311355732637984150800278250079184525892939400 : Int) * 1 * 21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) = N3.frac (6265540110308636379876880087032615642912423922161491978350434374464810710737518947120697505926311355732637984150800278250079184525892939400) (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (207269324527999786654485700988771898121321965895483290873238285219050476792247243030732606865100478363283811838836400821307721055537527857072011275673479593374767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365249588975 : Int) * (5637373772209901801941765187853123664414862723681195785019507445620155023623103672258939087052447419296478022951569243364393711090087890625 : Int) * (207269324527999786654485700988771898121321965895483290873238285219050476792247243030732606865100478363283811838836400821307721055537527857072011275673479593374767 : Int) = (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375 : Int) * 2564272844527 * 80829668718904294273149951084854944515258225047108990978111316368791921373985388766470244999081173925487327424235897445215624294116220751925867581121 := rfl
  have hBridge31 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) = N3.frac (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375) (207269324527999786654485700988771898121321965895483290873238285219050476792247243030732606865100478363283811838836400821307721055537527857072011275673479593374767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2564272844527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (365249588975 : Int) * (365249588975 : Int) * (6575495221178591913853729 : Int) = (133407262246406441550625 : Int) * 2564272844527 * 2564272844527 := rfl
  have hBridge36 : (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) = N3.frac (133407262246406441550625) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G034082P08LogY ^ 2) = (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogY) := pow_two q11EdgeS002G034082P08LogY
  have hBridge38 : (q11EdgeS002G034082P08LogY ^ 2) = N3.frac (133407262246406441550625) (6575495221178591913853729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6575495221178591913853729 - (133407262246406441550625 : Int) * 1) * (6575495221178591913853729 : Int) = (6442087958932185472303104 : Int) * 1 * 6575495221178591913853729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2)) = N3.frac (6442087958932185472303104) (6575495221178591913853729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (207269324527999786654485700988771898121321965895483290873238285219050476792247243030732606865100478363283811838836400821307721055537527857072011275673479593374767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6575495221178591913853729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203064130515557605468555995563677238656054072903798996006172979579673357946210541211508945395180953595795073497465633121399988009430435091056765178841974955835392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6442087958932185472303104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375 : Int) * 6575495221178591913853729 * (203064130515557605468555995563677238656054072903798996006172979579673357946210541211508945395180953595795073497465633121399988009430435091056765178841974955835392 : Int) = (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375 : Int) * 207269324527999786654485700988771898121321965895483290873238285219050476792247243030732606865100478363283811838836400821307721055537527857072011275673479593374767 * (6442087958932185472303104 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))) = N3.frac (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375) (203064130515557605468555995563677238656054072903798996006172979579673357946210541211508945395180953595795073497465633121399988009430435091056765178841974955835392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203064130515557605468555995563677238656054072903798996006172979579673357946210541211508945395180953595795073497465633121399988009430435091056765178841974955835392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375 : Int) * (101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 : Int) = (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375 : Int) * 1 * 203064130515557605468555995563677238656054072903798996006172979579673357946210541211508945395180953595795073497465633121399988009430435091056765178841974955835392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2)))) = N3.frac (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375) (101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G034082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G034082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G034082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((91547576047 : Int) * 1099511627776 - (1464761216751 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G034082P08LogUp - q11EdgeS002G034082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464761216751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1464761216751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1464761216751 : Int) = (1 : Int) * 1099511627776 * (1464761216751 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G034082P08LogUp - q11EdgeS002G034082P08LogDown) / q11EdgeS002G034082P08LogDown) = N3.frac (1) (1464761216751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6265540110308636379876880087032615642912423922161491978350434374464810710737518947120697505926311355732637984150800278250079184525892939400 : Int) * 101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 - (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375 : Int) * 21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939) * (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) = (961027630904096723738930432434757081604478630417370264439106890614896423665276266204132508694764333840948947498483130232876974994844918886215696751278283956733425 : Int) * 21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 * 101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) = N3.frac (961027630904096723738930432434757081604478630417370264439106890614896423665276266204132508694764333840948947498483130232876974994844918886215696751278283956733425) (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G034082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((961027630904096723738930432434757081604478630417370264439106890614896423665276266204132508694764333840948947498483130232876974994844918886215696751278283956733425 : Int) * 1 + (0 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) * (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) = (961027630904096723738930432434757081604478630417370264439106890614896423665276266204132508694764333840948947498483130232876974994844918886215696751278283956733425 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) + ((q11EdgeS002G034082P08LogK : Rat) * L2.lo)) = N3.frac (961027630904096723738930432434757081604478630417370264439106890614896423665276266204132508694764333840948947498483130232876974994844918886215696751278283956733425) (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6265540110308636379876880087032615642912423922161491978350434374464810710737518947120697505926311355732637984150800278250079184525892939400 : Int) * 101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 + (2059048453198111910584341591749317081097374443705605759414877556869713786354120031606390611315468164165838081548181282470096549125729501247406005859375 : Int) * 21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939) * (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) = (961027631039993921650005818533323626659933557769796977723676870736278342418677376103504430780786114187769846333428443615056939637871291128513843833607080343452175 : Int) * 21844383892983536825104946669619751919887484756230498177555738177134838266384501262058074354921744959725884111581667556251236747753094878939 * 101532065257778802734277997781838619328027036451899498003086489789836678973105270605754472697590476797897536748732816560699994004715217545528382589420987477917696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) = N3.frac (961027631039993921650005818533323626659933557769796977723676870736278342418677376103504430780786114187769846333428443615056939637871291128513843833607080343452175) (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464761216751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((961027631039993921650005818533323626659933557769796977723676870736278342418677376103504430780786114187769846333428443615056939637871291128513843833607080343452175 : Int) * 1464761216751 + (1 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) * (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) = (961027631042281364896857072281870367510861489533644291010447668984760219671259356393610232388875961776514993853215732224798453438703127829555287039405555538672143 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 * 1464761216751 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) + ((q11EdgeS002G034082P08LogUp - q11EdgeS002G034082P08LogDown) / q11EdgeS002G034082P08LogDown)) = N3.frac (961027631042281364896857072281870367510861489533644291010447668984760219671259356393610232388875961776514993853215732224798453438703127829555287039405555538672143) (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G034082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((961027631042281364896857072281870367510861489533644291010447668984760219671259356393610232388875961776514993853215732224798453438703127829555287039405555538672143 : Int) * 1 + (0 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) * (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Int) = (961027631042281364896857072281870367510861489533644291010447668984760219671259356393610232388875961776514993853215732224798453438703127829555287039405555538672143 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) + ((q11EdgeS002G034082P08LogUp - q11EdgeS002G034082P08LogDown) / q11EdgeS002G034082P08LogDown)) + ((q11EdgeS002G034082P08LogK : Rat) * L2.hi)) = N3.frac (961027631042281364896857072281870367510861489533644291010447668984760219671259356393610232388875961776514993853215732224798453438703127829555287039405555538672143) (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315368665870 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 ≤ (961027630904096723738930432434757081604478630417370264439106890614896423665276266204132508694764333840948947498483130232876974994844918886215696751278283956733425 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1817515555259691448505610841035046032871583004390175832651129950839039156775442951972000994955578630134679342658194302859576634802339615967098711294878262377840640 rfl
  have hInt114 : (961027630904096723738930432434757081604478630417370264439106890614896423665276266204132508694764333840948947498483130232876974994844918886215696751278283956733425 : Int) * 1099511627776 < ((315368665870 : Int)+1) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533042598247009041725563085765628404953309198522507601450724212225571249337030978017896604064907104195939370049988643643523167353262563035337914156014324393443327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) + ((q11EdgeS002G034082P08LogK : Rat) * L2.lo))) = N3.frac (315368665870) 1099511627776 := root129_rdn_cert (315368665870 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315368665916 : Int)-1) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 < (961027631042281364896857072281870367510861489533644291010447668984760219671259356393610232388875961776514993853215732224798453438703127829555287039405555538672143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2978018380652534651596416896607793305950769680844196714323486742880445811077384348630448976717218656705551608143486476003120282831475432101187789719778247728693247 rfl
  have hInt118 : (961027631042281364896857072281870367510861489533644291010447668984760219671259356393610232388875961776514993853215732224798453438703127829555287039405555538672143 : Int) * 1099511627776 ≤ (315368665916 : Int) * 3350558153506700490231173926800674437824892202912683434101854163064610406112473929989897599020485734330618712708182946503099802155602179002436625450892586771283968 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372539772854165838634757030192881131874122522068486719778367420184164595035089581359448622303267077625067104564696470499979519324126746901248835731114339042590720 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) + ((q11EdgeS002G034082P08LogUp - q11EdgeS002G034082P08LogDown) / q11EdgeS002G034082P08LogDown)) + ((q11EdgeS002G034082P08LogK : Rat) * L2.hi))) = N3.frac (315368665916) 1099511627776 := root129_rup_cert (315368665916 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G034082P08LogPositive.lo = N3.frac (157684332935) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G034082P08LogPositive.hi = N3.frac (78842166479) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315368665870 : Int) * 549755813888 = (157684332935 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) + ((q11EdgeS002G034082P08LogK : Rat) * L2.lo))) = q11EdgeS002G034082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315368665916 : Int) * 274877906944 = (78842166479 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P08LogY * q11EdgeS002G034082P08LogP6) / ((1 : Rat) - (q11EdgeS002G034082P08LogY ^ 2))))) + ((q11EdgeS002G034082P08LogUp - q11EdgeS002G034082P08LogDown) / q11EdgeS002G034082P08LogDown)) + ((q11EdgeS002G034082P08LogK : Rat) * L2.hi))) = q11EdgeS002G034082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G034082P08LogValue : QI := ⟨((157684332935 : Rat) / 549755813888), ((78842166479 : Rat) / 274877906944)⟩
theorem q11EdgeS002G034082P08LogValue_exact : logI q11EdgeS002G034082P08LogArgument = q11EdgeS002G034082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P08LogArgument q11EdgeS002G034082P08LogK q11EdgeS002G034082P08LogPositive q11EdgeS002G034082P08LogValue q11EdgeS002G034082P08LogK_exact q11EdgeS002G034082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P08LogArgument = N3.frac (132121836866226063918651045930712861165921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (132121836866226063918651045930712861165921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132121836866226063918651045930712861165920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P08LogPositive.lo = N3.frac (157684332935) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G034082P08LogPositive.hi = N3.frac (78842166479) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G034082P08LogValue.lo = N3.frac (157684332935) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G034082P08LogValue.hi = N3.frac (78842166479) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (157684332935 : Int) * 549755813888 = (157684332935 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G034082P08LogPositive.lo = q11EdgeS002G034082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78842166479 : Int) * 274877906944 = (78842166479 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G034082P08LogPositive.hi = q11EdgeS002G034082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P08AtanMagnitude : Rat := ((51140415098185441273 : Rat) / 9001219987500000000)
def q11EdgeS002G034082P08AtanReduced : Rat := ((9001219987500000000 : Rat) / 51140415098185441273)
def q11EdgeS002G034082P08AtanRatio : Rat := ((-15135535148185441273 : Rat) / 213562880380241765092)
def q11EdgeS002G034082P08AtanDown : Rat := ((-19481026921 : Rat) / 274877906944)
def q11EdgeS002G034082P08AtanUp : Rat := ((-77924107683 : Rat) / 1099511627776)
def q11EdgeS002G034082P08AtanIndex : Nat := 1
theorem q11EdgeS002G034082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P08AtanArgument = q11EdgeS002G034082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P08AtanArgument = N3.frac (51140415098185441273) (9001219987500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9001219987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9001219987499999999 rfl
  have hInt5 : (0 : Int) * 9001219987500000000 ≤ (51140415098185441273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51140415098185441273 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P08AtanMagnitude = N3.frac (51140415098185441273) (9001219987500000000) := rfl
  have hInt8 : (9001219987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9001219987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51140415098185441273 : Int) * 9001219987500000000 = (51140415098185441273 : Int) * 9001219987500000000 := rfl
  have hBridge11 : q11EdgeS002G034082P08AtanArgument = q11EdgeS002G034082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P08AtanMagnitude = q11EdgeS002G034082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P08AtanMagnitude = N3.frac (51140415098185441273) (9001219987500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9001219987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9001219987499999999 rfl
  have hInt5 : (1 : Int) * 9001219987500000000 < (51140415098185441273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42139195110685441272 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9001219987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9001219987500000000 * (51140415098185441273 : Int) = (9001219987500000000 : Int) * 1 * (51140415098185441273 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P08AtanMagnitude) = N3.frac (9001219987500000000) (51140415098185441273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P08AtanReduced = N3.frac (9001219987500000000) (51140415098185441273) := rfl
  have hInt14 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9001219987500000000 : Int) * 51140415098185441273 = (9001219987500000000 : Int) * 51140415098185441273 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P08AtanMagnitude) = q11EdgeS002G034082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P08AtanIndex_exact : atIdx q11EdgeS002G034082P08AtanReduced = q11EdgeS002G034082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P08AtanReduced = N3.frac (9001219987500000000) (51140415098185441273) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (51140415098185441273 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51140415098185441272 rfl
  have hInt12 : (1 : Int) * 51140415098185441273 ≤ (9001219987500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20869344801814558727 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G034082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (51140415098185441273 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51140415098185441272 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (9001219987500000000 : Int) * 8 < (3 : Int) * 51140415098185441273 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81411485394556323818 rfl
  have hBridge25 : q11EdgeS002G034082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G034082P08AtanIndex]
theorem q11EdgeS002G034082P08AtanRatio_exact : (q11EdgeS002G034082P08AtanReduced - (q11EdgeS002G034082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P08AtanReduced * ((q11EdgeS002G034082P08AtanIndex : Rat) / 4)) = q11EdgeS002G034082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P08AtanReduced = N3.frac (9001219987500000000) (51140415098185441273) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G034082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G034082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G034082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204561660392741765092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9001219987500000000 : Int) * 4 - (1 : Int) * 51140415098185441273) * (204561660392741765092 : Int) = (-15135535148185441273 : Int) * 51140415098185441273 * 4 := rfl
  have hBridge16 : (q11EdgeS002G034082P08AtanReduced - ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15135535148185441273) (204561660392741765092) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9001219987500000000 : Int) * (1 : Int) * (51140415098185441273 : Int) = (2250304996875000000 : Int) * 51140415098185441273 * 4 := rfl
  have hBridge22 : (q11EdgeS002G034082P08AtanReduced * ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2250304996875000000) (51140415098185441273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 51140415098185441273 + (2250304996875000000 : Int) * 1) * (51140415098185441273 : Int) = (53390720095060441273 : Int) * 1 * 51140415098185441273 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P08AtanReduced * ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (53390720095060441273) (51140415098185441273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (204561660392741765092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (51140415098185441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213562880380241765092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53390720095060441273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-15135535148185441273 : Int) * 51140415098185441273 * (213562880380241765092 : Int) = (-15135535148185441273 : Int) * 204561660392741765092 * (53390720095060441273 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P08AtanReduced - ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P08AtanReduced * ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15135535148185441273) (213562880380241765092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P08AtanRatio = N3.frac (-15135535148185441273) (213562880380241765092) := rfl
  have hInt35 : (213562880380241765092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (213562880380241765092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-15135535148185441273 : Int) * 213562880380241765092 = (-15135535148185441273 : Int) * 213562880380241765092 := rfl
  have hBridge38 : ((q11EdgeS002G034082P08AtanReduced - ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P08AtanReduced * ((q11EdgeS002G034082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P08AtanDown_exact : rdn q11EdgeS002G034082P08AtanRatio = q11EdgeS002G034082P08AtanDown := by
  have hBridge1 : q11EdgeS002G034082P08AtanRatio = N3.frac (-15135535148185441273) (213562880380241765092) := rfl
  have hInt2 : 0 < (213562880380241765092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-77924107684 : Int) * 213562880380241765092 ≤ (-15135535148185441273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12934262202156568080 rfl
  have hInt4 : (-15135535148185441273 : Int) * 1099511627776 < ((-77924107684 : Int)+1) * 213562880380241765092 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200628618178085197011 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P08AtanRatio) = N3.frac (-77924107684) 1099511627776 := root129_rdn_cert (-77924107684 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77924107684 : Int) * 274877906944 = (-19481026921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P08AtanRatio) = q11EdgeS002G034082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P08AtanUp_exact : rup q11EdgeS002G034082P08AtanRatio = q11EdgeS002G034082P08AtanUp := by
  have hBridge1 : q11EdgeS002G034082P08AtanRatio = N3.frac (-15135535148185441273) (213562880380241765092) := rfl
  have hInt2 : 0 < (213562880380241765092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-77924107683 : Int)-1) * 213562880380241765092 < (-15135535148185441273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12934262202156568079 rfl
  have hInt4 : (-15135535148185441273 : Int) * 1099511627776 ≤ (-77924107683 : Int) * 213562880380241765092 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200628618178085197012 rfl
  have hBridge5 : (rup q11EdgeS002G034082P08AtanRatio) = N3.frac (-77924107683) 1099511627776 := root129_rup_cert (-77924107683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P08AtanUp = N3.frac (-77924107683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77924107683 : Int) * 1099511627776 = (-77924107683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P08AtanRatio) = q11EdgeS002G034082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P08AtanH0 : Rat := ((8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G034082P08AtanH1 : Rat := ((37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G034082P08AtanH2 : Rat := ((297863583567658100161375250936066954599492517915667424406934146899383733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G034082P08AtanH3 : Rat := ((562991185405904178783854023580408756775827975455 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G034082P08AtanH4 : Rat := ((827720907295987016948327 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G034082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P08AtanP1 : Rat := ((379510409896726740241 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G034082P08AtanP2 : Rat := ((144028151219981545704316183801249888738081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G034082P08AtanP3 : Rat := ((54660182706162939929129086763339527930269435134692312171817521 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G034082P08AtanP4 : Rat := ((20744108343845871612221185795000495986070193112180333602651177532433181714619562561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G034082P08AtanP5 : Rat := ((7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G034082P08AtanP6 : Rat := ((2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G034082P08AtanH6_exact : hsum (-q11EdgeS002G034082P08AtanDown ^ 2) 6 0 = q11EdgeS002G034082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge8 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (-379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P08AtanH5_exact : hsum (-q11EdgeS002G034082P08AtanDown ^ 2) 5 1 = q11EdgeS002G034082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge8 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (-379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-379510409896726740241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH6)) = q11EdgeS002G034082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P08AtanDown ^ 2) 5 0 q11EdgeS002G034082P08AtanH6 q11EdgeS002G034082P08AtanH5 q11EdgeS002G034082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dcb0fb57919057dd : q11EdgeS002G034082P08AtanH4 = N3.frac (827720907295987016948327) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanH4_exact : hsum (-q11EdgeS002G034082P08AtanDown ^ 2) 4 2 = q11EdgeS002G034082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge8 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (-379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P08AtanH4 = N3.frac (827720907295987016948327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dcb0fb57919057dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-379510409896726740241 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-379510409896726740241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH5) = N3.frac (-379510409896726740241) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-379510409896726740241 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827720907295987016948327 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH5)) = N3.frac (827720907295987016948327) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827720907295987016948327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827720907295987016948327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH5)) = q11EdgeS002G034082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P08AtanDown ^ 2) 4 1 q11EdgeS002G034082P08AtanH5 q11EdgeS002G034082P08AtanH4 q11EdgeS002G034082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68c87eccea5a8fcc : q11EdgeS002G034082P08AtanH3 = N3.frac (562991185405904178783854023580408756775827975455) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanH3_exact : hsum (-q11EdgeS002G034082P08AtanDown ^ 2) 3 3 = q11EdgeS002G034082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge8 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (-379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P08AtanH3 = N3.frac (562991185405904178783854023580408756775827975455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_68c87eccea5a8fcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P08AtanH4 = N3.frac (827720907295987016948327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dcb0fb57919057dd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-379510409896726740241 : Int) * (827720907295987016948327 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-314128700807990587889602903084473890248526807 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH4) = N3.frac (-314128700807990587889602903084473890248526807) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-314128700807990587889602903084473890248526807 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562991185405904178783854023580408756775827975455 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH4)) = N3.frac (562991185405904178783854023580408756775827975455) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562991185405904178783854023580408756775827975455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562991185405904178783854023580408756775827975455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH4)) = q11EdgeS002G034082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P08AtanDown ^ 2) 3 2 q11EdgeS002G034082P08AtanH4 q11EdgeS002G034082P08AtanH3 q11EdgeS002G034082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37514e6875c018a2 : q11EdgeS002G034082P08AtanH2 = N3.frac (297863583567658100161375250936066954599492517915667424406934146899383733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanH2_exact : hsum (-q11EdgeS002G034082P08AtanDown ^ 2) 2 4 = q11EdgeS002G034082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge8 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (-379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P08AtanH2 = N3.frac (297863583567658100161375250936066954599492517915667424406934146899383733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_37514e6875c018a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P08AtanH3 = N3.frac (562991185405904178783854023580408756775827975455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_68c87eccea5a8fcc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-379510409896726740241 : Int) * (562991185405904178783854023580408756775827975455 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-213661015541638776378522469761342061959227888292488652708536708784655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH3) = N3.frac (-213661015541638776378522469761342061959227888292488652708536708784655) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-213661015541638776378522469761342061959227888292488652708536708784655 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297863583567658100161375250936066954599492517915667424406934146899383733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH3)) = N3.frac (297863583567658100161375250936066954599492517915667424406934146899383733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297863583567658100161375250936066954599492517915667424406934146899383733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297863583567658100161375250936066954599492517915667424406934146899383733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH3)) = q11EdgeS002G034082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P08AtanDown ^ 2) 2 3 q11EdgeS002G034082P08AtanH3 q11EdgeS002G034082P08AtanH2 q11EdgeS002G034082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d6c71345fa647821 : q11EdgeS002G034082P08AtanH1 = N3.frac (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanH1_exact : hsum (-q11EdgeS002G034082P08AtanDown ^ 2) 1 5 = q11EdgeS002G034082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge8 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (-379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P08AtanH1 = N3.frac (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d6c71345fa647821
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P08AtanH2 = N3.frac (297863583567658100161375250936066954599492517915667424406934146899383733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_37514e6875c018a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-379510409896726740241 : Int) * (297863583567658100161375250936066954599492517915667424406934146899383733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-113042330693069845093535228717333507618910540761937839048037901756153542584613409304871899653 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH2) = N3.frac (-113042330693069845093535228717333507618910540761937839048037901756153542584613409304871899653) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-113042330693069845093535228717333507618910540761937839048037901756153542584613409304871899653 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH2)) = N3.frac (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH2)) = q11EdgeS002G034082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P08AtanDown ^ 2) 1 4 q11EdgeS002G034082P08AtanH2 q11EdgeS002G034082P08AtanH1 q11EdgeS002G034082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_878b8a8748f93a03 : q11EdgeS002G034082P08AtanH0 = N3.frac (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanH0_exact : hsum (-q11EdgeS002G034082P08AtanDown ^ 2) 0 6 = q11EdgeS002G034082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge8 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (-379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P08AtanH0 = N3.frac (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_878b8a8748f93a03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P08AtanH1 = N3.frac (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d6c71345fa647821
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-379510409896726740241 : Int) * (37531382511968233029147341093087974908612225374184564072707837602312812877041848920964311608827 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-14243550361107905808594364112672288748646488750592802689633407800378217088000592807728520502905313175522990031707307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH1) = N3.frac (-14243550361107905808594364112672288748646488750592802689633407800378217088000592807728520502905313175522990031707307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-14243550361107905808594364112672288748646488750592802689633407800378217088000592807728520502905313175522990031707307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH1)) = N3.frac (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P08AtanDown ^ 2)) * q11EdgeS002G034082P08AtanH1)) = q11EdgeS002G034082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P08AtanDown ^ 2) 0 5 q11EdgeS002G034082P08AtanH1 q11EdgeS002G034082P08AtanH0 q11EdgeS002G034082P08AtanH1_exact hBridge33
theorem q11EdgeS002G034082P08AtanP0_exact : (q11EdgeS002G034082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca56ce4a0087cb41 : q11EdgeS002G034082P08AtanP1 = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanP1_exact : (q11EdgeS002G034082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P08AtanP1 = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca56ce4a0087cb41
  have hBridge2 : q11EdgeS002G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge10 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (379510409896726740241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08AtanP0 * (q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379510409896726740241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (379510409896726740241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P08AtanP0 * (q11EdgeS002G034082P08AtanDown ^ 2)) = q11EdgeS002G034082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08AtanDown ^ 2) 0 q11EdgeS002G034082P08AtanP0 q11EdgeS002G034082P08AtanP1 q11EdgeS002G034082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c17b99c75e51c8cb : q11EdgeS002G034082P08AtanP2 = N3.frac (144028151219981545704316183801249888738081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanP2_exact : (q11EdgeS002G034082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P08AtanP2 = N3.frac (144028151219981545704316183801249888738081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c17b99c75e51c8cb
  have hBridge2 : q11EdgeS002G034082P08AtanP1 = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca56ce4a0087cb41
  have hBridge3 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge10 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379510409896726740241 : Int) * (379510409896726740241 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (144028151219981545704316183801249888738081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08AtanP1 * (q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (144028151219981545704316183801249888738081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144028151219981545704316183801249888738081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (144028151219981545704316183801249888738081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P08AtanP1 * (q11EdgeS002G034082P08AtanDown ^ 2)) = q11EdgeS002G034082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08AtanDown ^ 2) 1 q11EdgeS002G034082P08AtanP1 q11EdgeS002G034082P08AtanP2 q11EdgeS002G034082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ccb57875aaa92054 : q11EdgeS002G034082P08AtanP3 = N3.frac (54660182706162939929129086763339527930269435134692312171817521) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanP3_exact : (q11EdgeS002G034082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P08AtanP3 = N3.frac (54660182706162939929129086763339527930269435134692312171817521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ccb57875aaa92054
  have hBridge2 : q11EdgeS002G034082P08AtanP2 = N3.frac (144028151219981545704316183801249888738081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c17b99c75e51c8cb
  have hBridge3 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge10 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144028151219981545704316183801249888738081 : Int) * (379510409896726740241 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (54660182706162939929129086763339527930269435134692312171817521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08AtanP2 * (q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (54660182706162939929129086763339527930269435134692312171817521) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54660182706162939929129086763339527930269435134692312171817521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (54660182706162939929129086763339527930269435134692312171817521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P08AtanP2 * (q11EdgeS002G034082P08AtanDown ^ 2)) = q11EdgeS002G034082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08AtanDown ^ 2) 2 q11EdgeS002G034082P08AtanP2 q11EdgeS002G034082P08AtanP3 q11EdgeS002G034082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66f2c171c3b990de : q11EdgeS002G034082P08AtanP4 = N3.frac (20744108343845871612221185795000495986070193112180333602651177532433181714619562561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanP4_exact : (q11EdgeS002G034082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P08AtanP4 = N3.frac (20744108343845871612221185795000495986070193112180333602651177532433181714619562561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66f2c171c3b990de
  have hBridge2 : q11EdgeS002G034082P08AtanP3 = N3.frac (54660182706162939929129086763339527930269435134692312171817521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ccb57875aaa92054
  have hBridge3 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge10 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54660182706162939929129086763339527930269435134692312171817521 : Int) * (379510409896726740241 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (20744108343845871612221185795000495986070193112180333602651177532433181714619562561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08AtanP3 * (q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (20744108343845871612221185795000495986070193112180333602651177532433181714619562561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20744108343845871612221185795000495986070193112180333602651177532433181714619562561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (20744108343845871612221185795000495986070193112180333602651177532433181714619562561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P08AtanP3 * (q11EdgeS002G034082P08AtanDown ^ 2)) = q11EdgeS002G034082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08AtanDown ^ 2) 3 q11EdgeS002G034082P08AtanP3 q11EdgeS002G034082P08AtanP4 q11EdgeS002G034082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_69098188a9748af5 : q11EdgeS002G034082P08AtanP5 = N3.frac (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanP5_exact : (q11EdgeS002G034082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P08AtanP5 = N3.frac (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_69098188a9748af5
  have hBridge2 : q11EdgeS002G034082P08AtanP4 = N3.frac (20744108343845871612221185795000495986070193112180333602651177532433181714619562561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66f2c171c3b990de
  have hBridge3 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge10 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20744108343845871612221185795000495986070193112180333602651177532433181714619562561 : Int) * (379510409896726740241 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08AtanP4 * (q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P08AtanP4 * (q11EdgeS002G034082P08AtanDown ^ 2)) = q11EdgeS002G034082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08AtanDown ^ 2) 4 q11EdgeS002G034082P08AtanP4 q11EdgeS002G034082P08AtanP5 q11EdgeS002G034082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_272264cb6f2b504e : q11EdgeS002G034082P08AtanP6 = N3.frac (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanP6_exact : (q11EdgeS002G034082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P08AtanP6 = N3.frac (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_272264cb6f2b504e
  have hBridge2 : q11EdgeS002G034082P08AtanP5 = N3.frac (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_69098188a9748af5
  have hBridge3 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19481026921 : Int) * (-19481026921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (379510409896726740241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P08AtanDown ^ 2) = (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanDown) := pow_two q11EdgeS002G034082P08AtanDown
  have hBridge10 : (q11EdgeS002G034082P08AtanDown ^ 2) = N3.frac (379510409896726740241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7872605060515056022898589243678131542306766131279470500597433253318633741745576559021004917774895717201 : Int) * (379510409896726740241 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P08AtanP5 * (q11EdgeS002G034082P08AtanDown ^ 2)) = N3.frac (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P08AtanP5 * (q11EdgeS002G034082P08AtanDown ^ 2)) = q11EdgeS002G034082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P08AtanDown ^ 2) 5 q11EdgeS002G034082P08AtanP5 q11EdgeS002G034082P08AtanP6 q11EdgeS002G034082P08AtanP5_exact hBridge19
def q11EdgeS002G034082P08AtanSeries : QI := ⟨((-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689 : Rat) / (45045 * 2 ^ 494)), ((-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G034082P08AtanShifted : QI := ⟨((38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G034082P08AtanPositive : QI := ⟨((306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G034082P08AtanValue : QI := ⟨((1535545971793 : Rat) / 1099511627776), ((1535545971795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dcfc813d0af33187 : q11EdgeS002G034082P08AtanSeries.lo = N3.frac (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b807252602675a0 : q11EdgeS002G034082P08AtanSeries.hi = N3.frac (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanSeries_exact : atser q11EdgeS002G034082P08AtanRatio = q11EdgeS002G034082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P08AtanRatio q11EdgeS002G034082P08AtanDown q11EdgeS002G034082P08AtanUp q11EdgeS002G034082P08AtanH0 q11EdgeS002G034082P08AtanP6 q11EdgeS002G034082P08AtanSeries
    q11EdgeS002G034082P08AtanDown_exact q11EdgeS002G034082P08AtanUp_exact q11EdgeS002G034082P08AtanH0_exact q11EdgeS002G034082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P08AtanDown = N3.frac (-19481026921) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G034082P08AtanUp = N3.frac (-77924107683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P08AtanH0 = N3.frac (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_878b8a8748f93a03
  have hBridge7 : q11EdgeS002G034082P08AtanP6 = N3.frac (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_272264cb6f2b504e
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19481026921 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19481026920 rfl
  have hBridge11 : q11EdgeS002G034082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-19481026921 : Int) * (8518753416545571498600585257574679075913934547009580491337918882556585904051864080226673515320609230286662384119112533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-165954064641085005187568315229168042245814761589325577596670405059199087302683487127128730534238494361335558452262474126001500893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanH0) = N3.frac (-165954064641085005187568315229168042245814761589325577596670405059199087302683487127128730534238494361335558452262474126001500893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G034082P08AtanDown) = N3.frac (19481026921) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19481026921) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19481026921 : Int) * (2987735573471114135028623697306634150577758132899567717525748886882412062911058164394177724887769325731612320718364522585441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (58204157139620147880356247352809095079303273890843174494381637576042053158985469729159819914197165938215557640649745323578288643657161 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G034082P08AtanDown) * q11EdgeS002G034082P08AtanP6) = N3.frac (58204157139620147880356247352809095079303273890843174494381637576042053158985469729159819914197165938215557640649745323578288643657161) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (58204157139620147880356247352809095079303273890843174494381637576042053158985469729159819914197165938215557640649745323578288643657161 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (58204157139620147880356247352809095079303273890843174494381637576042053158985469729159819914197165938215557640649745323578288643657161 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G034082P08AtanDown) * q11EdgeS002G034082P08AtanP6) / (13 : Rat)) = N3.frac (58204157139620147880356247352809095079303273890843174494381637576042053158985469729159819914197165938215557640649745323578288643657161) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-165954064641085005187568315229168042245814761589325577596670405059199087302683487127128730534238494361335558452262474126001500893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (58204157139620147880356247352809095079303273890843174494381637576042053158985469729159819914197165938215557640649745323578288643657161 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanH0) - (((-q11EdgeS002G034082P08AtanDown) * q11EdgeS002G034082P08AtanP6) / (13 : Rat))) = N3.frac (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-165954064641085005187568315229168042245814761589325577596670405059199087302683487127128730534238494361335558452262474126001500893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (58204157139620147880356247352809095079303273890843174494381637576042053158985469729159819914197165938215557640649745323578288643657161 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-163008749811864606419365170790811699487113869506538349886367616424696389478611633493257962640519579484520940628767508074127005560187632817252671452686959 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanH0) + (((-q11EdgeS002G034082P08AtanDown) * q11EdgeS002G034082P08AtanP6) / (13 : Rat))) = N3.frac (-163008749811864606419365170790811699487113869506538349886367616424696389478611633493257962640519579484520940628767508074127005560187632817252671452686959) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-77924107683 : Int) * 274877906944 - (-19481026921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G034082P08AtanUp - q11EdgeS002G034082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-163008749811864606419365170790811699487113869506538349886367616424696389478611633493257962640519579484520940628767508074127005560187632817252671452686959 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanH0) + (((-q11EdgeS002G034082P08AtanDown) * q11EdgeS002G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P08AtanUp - q11EdgeS002G034082P08AtanDown)) = N3.frac (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G034082P08AtanSeries.lo = N3.frac (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcfc813d0af33187
  have hBridge53 : q11EdgeS002G034082P08AtanSeries.hi = N3.frac (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b807252602675a0
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanH0) - (((-q11EdgeS002G034082P08AtanDown) * q11EdgeS002G034082P08AtanP6) / (13 : Rat))) = q11EdgeS002G034082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G034082P08AtanDown * q11EdgeS002G034082P08AtanH0) + (((-q11EdgeS002G034082P08AtanDown) * q11EdgeS002G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P08AtanUp - q11EdgeS002G034082P08AtanDown)) = q11EdgeS002G034082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_115802a47079ce95 : q11EdgeS002G034082P08AtanShifted.lo = N3.frac (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_265c3e4953429c30 : q11EdgeS002G034082P08AtanShifted.hi = N3.frac (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanShifted_exact : atanS q11EdgeS002G034082P08AtanReduced = q11EdgeS002G034082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P08AtanReduced q11EdgeS002G034082P08AtanRatio q11EdgeS002G034082P08AtanIndex q11EdgeS002G034082P08AtanSeries q11EdgeS002G034082P08AtanShifted
    q11EdgeS002G034082P08AtanIndex_exact q11EdgeS002G034082P08AtanRatio_exact q11EdgeS002G034082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G034082P08AtanSeries.lo = N3.frac (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcfc813d0af33187
  have hBridge9 : q11EdgeS002G034082P08AtanSeries.hi = N3.frac (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b807252602675a0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-163008749811865009774174148358436510355908024473567249458055679967895635543360035464686354409824802562072946015127459907941455262922725214792971996812689 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G034082P08AtanSeries.lo) = N3.frac (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-163008749809769217597867851598184864867829698994540924280469360935072087013197752102341610035320969828239245920883697015838732921146604584909570833197679 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G034082P08AtanSeries.hi) = N3.frac (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G034082P08AtanShifted.lo = N3.frac (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_115802a47079ce95
  have hBridge21 : q11EdgeS002G034082P08AtanShifted.hi = N3.frac (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_265c3e4953429c30
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G034082P08AtanSeries.lo) = q11EdgeS002G034082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G034082P08AtanSeries.hi) = q11EdgeS002G034082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G034082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_69a64391f3b12c4a : q11EdgeS002G034082P08AtanPositive.lo = N3.frac (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b21b2094f100e6ea : q11EdgeS002G034082P08AtanPositive.hi = N3.frac (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P08AtanPositive_exact : atanP q11EdgeS002G034082P08AtanMagnitude = q11EdgeS002G034082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P08AtanMagnitude q11EdgeS002G034082P08AtanReduced q11EdgeS002G034082P08AtanShifted q11EdgeS002G034082P08AtanPositive
    q11EdgeS002G034082P08AtanReduced_exact q11EdgeS002G034082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P08AtanMagnitude = N3.frac (51140415098185441273) (9001219987500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9001219987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9001219987499999999 rfl
  have hInt7 : (1 : Int) * 9001219987500000000 < (51140415098185441273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42139195110685441272 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P08AtanShifted.lo = N3.frac (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_115802a47079ce95
  have hBridge24 : q11EdgeS002G034082P08AtanShifted.hi = N3.frac (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_265c3e4953429c30
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (38280359620302572586847261715975780985581710679006344523774715862309216479208587833362993794956227239359489479418720143421365333852595819678215053303227220103453218497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P08AtanShifted.hi) = N3.frac (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (38280359620102702269300979376102662685879154112939478574458807758085120519522940562472155389933691877093797411304973603750692900406659963708788932316319357886959184191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P08AtanShifted.lo) = N3.frac (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P08AtanPositive.lo = N3.frac (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69a64391f3b12c4a
  have hBridge46 : q11EdgeS002G034082P08AtanPositive.hi = N3.frac (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b21b2094f100e6ea
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P08AtanShifted.hi) = q11EdgeS002G034082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P08AtanShifted.lo) = q11EdgeS002G034082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P08AtanValue_exact : atanI q11EdgeS002G034082P08AtanArgument = q11EdgeS002G034082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P08AtanArgument q11EdgeS002G034082P08AtanMagnitude q11EdgeS002G034082P08AtanPositive q11EdgeS002G034082P08AtanValue
    q11EdgeS002G034082P08AtanMagnitude_exact q11EdgeS002G034082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P08AtanArgument = N3.frac (51140415098185441273) (9001219987500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9001219987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9001219987499999999 rfl
  have hInt7 : (0 : Int) * 9001219987500000000 ≤ (51140415098185441273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51140415098185441273 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P08AtanPositive.lo = N3.frac (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69a64391f3b12c4a
  have hBridge10 : q11EdgeS002G034082P08AtanPositive.hi = N3.frac (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b21b2094f100e6ea
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1535545971793 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207485171771258093159214408096738819084900003249228739353475094743006035132704891617524544492292918664445864855773173120972684028978255464203253652917645503177601056768 rfl
  have hInt13 : (306850992602564691713334732541375952116761264668213458778033258814070600562318171621373208380957335408440312734456530291606550135849470592995731744225858418173554714943 : Int) * 1099511627776 < ((1535545971793 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12232271117779203813573165678313018793921251963808175475354163454376574203445643317349187402230512336951641569795203954535837946761652053955872875082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P08AtanPositive.lo) = N3.frac (1535545971793) 1099511627776 := root129_rdn_cert (1535545971793 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1535545971795 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207527468279549122326129778033282279879340091651929524628880566060729980342805834463680089865123276395822011985988172416116648263280636023460972781981535917718963748863 rfl
  have hInt17 : (306850992602764562031979602095694256901327759103155583916743273194359881096147965183250959832660623445380373462042893986284210101423248334342700475091465817980844381889 : Int) * 1099511627776 ≤ (1535545971795 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12189974609488174646657795741769557999481163561107390199948692136652628993344700471193642029400154605575494439580204659391873712459271494698153746018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS002G034082P08AtanPositive.hi) = N3.frac (1535545971795) 1099511627776 := root129_rup_cert (1535545971795 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P08AtanValue.lo = N3.frac (1535545971793) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082P08AtanValue.hi = N3.frac (1535545971795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1535545971793 : Int) * 1099511627776 = (1535545971793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P08AtanPositive.lo) = q11EdgeS002G034082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1535545971795 : Int) * 1099511627776 = (1535545971795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P08AtanPositive.hi) = q11EdgeS002G034082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P08 : EV := ⟨⟨((-190844971495 : Rat) / 274877906944), ((-763379885953 : Rat) / 1099511627776)⟩, ⟨((157684332935 : Rat) / 1099511627776), ((78842166479 : Rat) / 549755813888)⟩, ⟨((1535545971793 : Rat) / 1099511627776), ((1535545971795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082P08AtU_exact : edge q11EdgeS002G034082P08U q11EdgeS002G034082Y = q11EdgeS002G034082P08 := by
  refine q11Edge082_exact q11EdgeS002G034082P08U q11EdgeS002G034082Y q11EdgeS002G034082P08LogArgument q11EdgeS002G034082P08AtanArgument q11EdgeS002G034082P08LogValue q11EdgeS002G034082P08AtanValue q11EdgeS002G034082P08
    q11EdgeS002G034082P08LogArgument_exact q11EdgeS002G034082P08AtanArgument_exact q11EdgeS002G034082P08LogValue_exact q11EdgeS002G034082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P08U = N3.frac (357982905687298088911) (314922578426440445000) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (314922578426440445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314922578426440444999 rfl
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (357982905687298088911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357982905687298088911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P08LogValue.lo = N3.frac (157684332935) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G034082P08LogValue.hi = N3.frac (78842166479) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (157684332935 : Int) * (1099511627776 : Int) = (157684332935 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.lo) = N3.frac (157684332935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78842166479 : Int) * (549755813888 : Int) = (78842166479 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.hi) = N3.frac (78842166479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P08AtanValue.lo = N3.frac (1535545971793) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082P08AtanValue.hi = N3.frac (1535545971795) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((157684332935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941827294841 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941827294841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (357982905687298088911 : Int) * (-941827294841 : Int) * (346261036829070554359471800320000 : Int) = (-337158071662788792933436229608151 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.lo) - (1 : Rat))) = N3.frac (-337158071662788792933436229608151) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1535545971793 : Int) * (2164131480181690964746698752 : Int) = (604703185319986498050703125 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.lo) = N3.frac (604703185319986498050703125) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-337158071662788792933436229608151 : Int) * 2164131480181690964746698752 + (604703185319986498050703125 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (-240405562011590953245323729608151 : Int) * 346261036829070554359471800320000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.lo)) = N3.frac (-240405562011590953245323729608151) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78842166479 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470913647409 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470913647409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173130518414535277179735900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (357982905687298088911 : Int) * (-470913647409 : Int) * (173130518414535277179735900160000 : Int) = (-168579035827277593051314186781599 : Int) * 314922578426440445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.hi) - (1 : Rat))) = N3.frac (-168579035827277593051314186781599) (173130518414535277179735900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1535545971795 : Int) * (2164131480181690964746698752 : Int) = (604703185320774104799609375 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.hi) = N3.frac (604703185320774104799609375) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173130518414535277179735900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173130518414535277179735900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-168579035827277593051314186781599 : Int) * 2164131480181690964746698752 + (604703185320774104799609375 : Int) * 173130518414535277179735900160000) * (173130518414535277179735900160000 : Int) = (-120202781001615664667345436781599 : Int) * 173130518414535277179735900160000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.hi)) = N3.frac (-120202781001615664667345436781599) (173130518414535277179735900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-763379885980 : Int) * 346261036829070554359471800320000 ≤ (-240405562011590953245323729608151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123982554067571059769534865997824 rfl
  have hInt80 : (-240405562011590953245323729608151 : Int) * 1099511627776 < ((-763379885980 : Int)+1) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222278482761499494589936934322175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.lo))) = N3.frac (-763379885980) 1099511627776 := root129_rdn_cert (-763379885980 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173130518414535277179735900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-763379885953 : Int)-1) * 173130518414535277179735900160000 < (-120202781001615664667345436781599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156349645043419475358711258546175 rfl
  have hInt84 : (-120202781001615664667345436781599 : Int) * 1099511627776 ≤ (-763379885953 : Int) * 173130518414535277179735900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16780873371115801821024641613824 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.hi))) = N3.frac (-763379885953) 1099511627776 := root129_rup_cert (-763379885953 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P08.g.lo = N3.frac (-190844971495) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-763379885980 : Int) * 274877906944 = (-190844971495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.lo))) = q11EdgeS002G034082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P08.g.hi = N3.frac (-763379885953) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-763379885953 : Int) * 1099511627776 = (-763379885953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P08AtanValue.hi))) = q11EdgeS002G034082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P08.l.lo = N3.frac (157684332935) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157684332935 : Int) * 1099511627776 = (157684332935 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.lo) = q11EdgeS002G034082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P08.l.hi = N3.frac (78842166479) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78842166479 : Int) * 549755813888 = (78842166479 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P08LogValue.hi) = q11EdgeS002G034082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P08.a.lo = N3.frac (1535545971793) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1535545971793 : Int) * 1099511627776 = (1535545971793 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082P08AtanValue.lo = q11EdgeS002G034082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P08.a.hi = N3.frac (1535545971795) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1535545971795 : Int) * 1099511627776 = (1535545971795 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082P08AtanValue.hi = q11EdgeS002G034082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P08_exact : edge (q11EdgeS002G034082X - pinnedEdge 8) q11EdgeS002G034082Y = q11EdgeS002G034082P08 := by
  rw [q11EdgeS002G034082P08U_exact]
  exact q11EdgeS002G034082P08AtU_exact

end Li2Lean.P0.Q11Data
end
