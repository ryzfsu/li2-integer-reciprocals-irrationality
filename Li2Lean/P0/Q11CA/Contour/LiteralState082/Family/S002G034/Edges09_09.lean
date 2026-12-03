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
def q11EdgeS002G034082F00U : Rat := ((909097417933568867661 : Rat) / 314922578426440445000)
def q11EdgeS002G034082F00LogArgument : Rat := ((830428191395387087743666943939841731610921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082F00AtanArgument : Rat := ((43290353234931850841 : Rat) / 3000406662500000000)
theorem q11EdgeS002G034082F00U_exact : q11EdgeS002G034082X + frequencyEdge 0 = q11EdgeS002G034082F00U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 2 + (1 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (909097417933568867661 : Int) * 314922578426440445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G034082X + frequencyEdge 0) = N3.frac (909097417933568867661) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082F00U = N3.frac (909097417933568867661) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (909097417933568867661 : Int) * 314922578426440445000 = (909097417933568867661 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X + frequencyEdge 0) = q11EdgeS002G034082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082F00LogArgument_exact : q11EdgeS002G034082F00U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082F00LogArgument := by
  have hBridge1 : q11EdgeS002G034082F00U = N3.frac (909097417933568867661) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (909097417933568867661 : Int) * (909097417933568867661 : Int) * (99176230402757532787585873131798025000000 : Int) = (826458115293481982236010693939841731610921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082F00U * q11EdgeS002G034082F00U) = N3.frac (826458115293481982236010693939841731610921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00U ^ 2) = (q11EdgeS002G034082F00U * q11EdgeS002G034082F00U) := pow_two q11EdgeS002G034082F00U
  have hBridge8 : (q11EdgeS002G034082F00U ^ 2) = N3.frac (826458115293481982236010693939841731610921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((826458115293481982236010693939841731610921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (830428191395387087743666943939841731610921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082F00U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (830428191395387087743666943939841731610921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082F00LogArgument = N3.frac (830428191395387087743666943939841731610921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (830428191395387087743666943939841731610921 : Int) * 99176230402757532787585873131798025000000 = (830428191395387087743666943939841731610921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082F00U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082F00AtanArgument_exact : q11EdgeS002G034082F00U / q11EdgeS002G034082Y = q11EdgeS002G034082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G034082F00U = N3.frac (909097417933568867661) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3000406662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (909097417933568867661 : Int) * 62984515685288089 * (3000406662500000000 : Int) = (43290353234931850841 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082F00U / q11EdgeS002G034082Y) = N3.frac (43290353234931850841) (3000406662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082F00AtanArgument = N3.frac (43290353234931850841) (3000406662500000000) := rfl
  have hInt10 : (3000406662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3000406662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (43290353234931850841 : Int) * 3000406662500000000 = (43290353234931850841 : Int) * 3000406662500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082F00U / q11EdgeS002G034082Y) = q11EdgeS002G034082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082F00LogK : Int := 3
def q11EdgeS002G034082F00LogDown : Rat := ((1150811853763 : Rat) / 1099511627776)
def q11EdgeS002G034082F00LogUp : Rat := ((287702963441 : Rat) / 274877906944)
def q11EdgeS002G034082F00LogY : Rat := ((51300225987 : Rat) / 2250323481539)
theorem q11EdgeS002G034082F00LogK_exact : logRed q11EdgeS002G034082F00LogArgument = q11EdgeS002G034082F00LogK := by
  have hBridge1 : q11EdgeS002G034082F00LogArgument = N3.frac (830428191395387087743666943939841731610921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-21677936755711602947581591047566905292519 : Int) * 830428191395387087743666943939841731610921 + (181514963213691959127975240663503072615464 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082F00LogArgument.num = (830428191395387087743666943939841731610921 : Int) ∧ q11EdgeS002G034082F00LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (-21677936755711602947581591047566905292519) (181514963213691959127975240663503072615464) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 830428191395387087743666943939841731610921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (830428191395387087743666943939841731610921 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 830428191395387087743666943939841731610921 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (793409843222060262300686985054384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (830428191395387087743666943939841731610921 : Int) * 1 * (793409843222060262300686985054384200000000 : Int) = (830428191395387087743666943939841731610921 : Int) * 99176230402757532787585873131798025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082F00LogArgument / pow2z (3 : Int)) = N3.frac (830428191395387087743666943939841731610921) (793409843222060262300686985054384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (793409843222060262300686985054384200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793409843222060262300686985054384199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (830428191395387087743666943939841731610921 : Int) * 3 ≤ (4 : Int) * 793409843222060262300686985054384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 682354798702079785971747108398011605167237 rfl
  have hBridge42 : (q11EdgeS002G034082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (793409843222060262300686985054384200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793409843222060262300686985054384199999999 rfl
  have hInt45 : (2 : Int) * 793409843222060262300686985054384200000000 ≤ (830428191395387087743666943939841731610921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 904464887742040738629626861710756794832763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G034082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 830428191395387087743666943939841731610921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G034082F00LogDown_exact : rdn (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK) = q11EdgeS002G034082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogArgument = N3.frac (830428191395387087743666943939841731610921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793409843222060262300686985054384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (830428191395387087743666943939841731610921 : Int) * 1 * (793409843222060262300686985054384200000000 : Int) = (830428191395387087743666943939841731610921 : Int) * 99176230402757532787585873131798025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK) = N3.frac (830428191395387087743666943939841731610921) (793409843222060262300686985054384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793409843222060262300686985054384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1150811853763 : Int) * 793409843222060262300686985054384200000000 ≤ (830428191395387087743666943939841731610921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31362348299767987655364370920518808541696 rfl
  have hInt18 : (830428191395387087743666943939841731610921 : Int) * 1099511627776 < ((1150811853763 : Int)+1) * 793409843222060262300686985054384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762047494922292274645322614133865391458303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK)) = N3.frac (1150811853763) 1099511627776 := root129_rdn_cert (1150811853763 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F00LogDown = N3.frac (1150811853763) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150811853763 : Int) * 1099511627776 = (1150811853763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK)) = q11EdgeS002G034082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F00LogUp_exact : rup (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK) = q11EdgeS002G034082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogArgument = N3.frac (830428191395387087743666943939841731610921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793409843222060262300686985054384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (830428191395387087743666943939841731610921 : Int) * 1 * (793409843222060262300686985054384200000000 : Int) = (830428191395387087743666943939841731610921 : Int) * 99176230402757532787585873131798025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK) = N3.frac (830428191395387087743666943939841731610921) (793409843222060262300686985054384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793409843222060262300686985054384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1150811853764 : Int)-1) * 793409843222060262300686985054384200000000 < (830428191395387087743666943939841731610921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31362348299767987655364370920518808541695 rfl
  have hInt18 : (830428191395387087743666943939841731610921 : Int) * 1099511627776 ≤ (1150811853764 : Int) * 793409843222060262300686985054384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 762047494922292274645322614133865391458304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK)) = N3.frac (1150811853764) 1099511627776 := root129_rup_cert (1150811853764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F00LogUp = N3.frac (287702963441) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150811853764 : Int) * 274877906944 = (287702963441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082F00LogArgument / pow2z q11EdgeS002G034082F00LogK)) = q11EdgeS002G034082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F00LogY_exact : logCoordinate q11EdgeS002G034082F00LogDown = q11EdgeS002G034082F00LogY := by
  have hBridge1 : q11EdgeS002G034082F00LogDown = N3.frac (1150811853763) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1150811853763 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (51300225987 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082F00LogDown - (1 : Rat)) = N3.frac (51300225987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1150811853763 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2250323481539 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082F00LogDown + (1 : Rat)) = N3.frac (2250323481539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51300225987 : Int) * 1099511627776 * (2250323481539 : Int) = (51300225987 : Int) * 1099511627776 * (2250323481539 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082F00LogDown - (1 : Rat)) / (q11EdgeS002G034082F00LogDown + (1 : Rat))) = N3.frac (51300225987) (2250323481539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082F00LogDown = ((q11EdgeS002G034082F00LogDown - (1 : Rat)) / (q11EdgeS002G034082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082F00LogDown = N3.frac (51300225987) (2250323481539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt23 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51300225987 : Int) * 2250323481539 = (51300225987 : Int) * 2250323481539 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082F00LogDown = q11EdgeS002G034082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082F00LogH0 : Rat := ((183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276 : Rat) / 183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055)
def q11EdgeS002G034082F00LogH1 : Rat := ((36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927 : Rat) / 108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365)
def q11EdgeS002G034082F00LogH2 : Rat := ((1428971762646030689140268612835913356002665062734843772014363768463462766496 : Rat) / 7142206476849433814910626290349164908200834626584034514444717993026897261855)
def q11EdgeS002G034082F00LogH3 : Rat := ((40313456565245547338506176471318805185178237739425 : Rat) / 282080128620121021374570762717087950649047494281851)
def q11EdgeS002G034082F00LogH4 : Rat := ((55727198905900722243011252 : Rat) / 501331621385014801307043579)
def q11EdgeS002G034082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F00LogP1 : Rat := ((2631713186317270124169 : Rat) / 5063955771565806073808521)
def q11EdgeS002G034082F00LogP2 : Rat := ((6925914295036198534699489516558212677940561 : Rat) / 25643648056374638306779160247007995513549772207441)
def q11EdgeS002G034082F00LogP3 : Rat := ((18227019977550043719452511917648856535147883625784257795671518809 : Rat) / 129858299579080614816556841642712089240015175028800627535358508964125404761)
def q11EdgeS002G034082F00LogP4 : Rat := ((47968288822186762922867806277780718918182362813417156982822163175130524477268248994721 : Rat) / 657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481)
def q11EdgeS002G034082F00LogP5 : Rat := ((126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849 : Rat) / 3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601)
def q11EdgeS002G034082F00LogP6 : Rat := ((332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481 : Rat) / 16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121)
theorem q11EdgeS002G034082F00LogH6_exact : hsum (q11EdgeS002G034082F00LogY ^ 2) 6 0 = q11EdgeS002G034082F00LogH6 := by
  have hBridge1 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt2 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge6 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge8 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082F00LogH5_exact : hsum (q11EdgeS002G034082F00LogY ^ 2) 5 1 = q11EdgeS002G034082F00LogH5 := by
  have hBridge1 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt2 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge6 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge8 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2631713186317270124169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5063955771565806073808521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH6)) = q11EdgeS002G034082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 5 0 q11EdgeS002G034082F00LogH6 q11EdgeS002G034082F00LogH5 q11EdgeS002G034082F00LogH6_exact hBridge32
theorem q11EdgeS002G034082F00LogH4_exact : hsum (q11EdgeS002G034082F00LogY ^ 2) 4 2 = q11EdgeS002G034082F00LogH4 := by
  have hBridge1 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt2 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge6 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge8 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogH4 = N3.frac (55727198905900722243011252) (501331621385014801307043579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55703513487223866811893731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2631713186317270124169 : Int) * (1 : Int) * (55703513487223866811893731 : Int) = (2631713186317270124169 : Int) * 5063955771565806073808521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH5) = N3.frac (2631713186317270124169) (55703513487223866811893731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55703513487223866811893731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501331621385014801307043579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55703513487223866811893731 + (2631713186317270124169 : Int) * 9) * (501331621385014801307043579 : Int) = (55727198905900722243011252 : Int) * 9 * 55703513487223866811893731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH5)) = N3.frac (55727198905900722243011252) (501331621385014801307043579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501331621385014801307043579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501331621385014801307043579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55727198905900722243011252 : Int) * 501331621385014801307043579 = (55727198905900722243011252 : Int) * 501331621385014801307043579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH5)) = q11EdgeS002G034082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 4 1 q11EdgeS002G034082F00LogH5 q11EdgeS002G034082F00LogH4 q11EdgeS002G034082F00LogH5_exact hBridge32
theorem q11EdgeS002G034082F00LogH3_exact : hsum (q11EdgeS002G034082F00LogY ^ 2) 3 3 = q11EdgeS002G034082F00LogH3 := by
  have hBridge1 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt2 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge6 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge8 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogH3 = N3.frac (40313456565245547338506176471318805185178237739425) (282080128620121021374570762717087950649047494281851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F00LogH4 = N3.frac (55727198905900722243011252) (501331621385014801307043579) := rfl
  have hInt19 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501331621385014801307043579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282080128620121021374570762717087950649047494281851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2631713186317270124169 : Int) * (55727198905900722243011252 : Int) * (282080128620121021374570762717087950649047494281851 : Int) = (16295333799687142138924654591955092457167127732 : Int) * 5063955771565806073808521 * 501331621385014801307043579 := rfl
  have hBridge23 : ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH4) = N3.frac (16295333799687142138924654591955092457167127732) (282080128620121021374570762717087950649047494281851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282080128620121021374570762717087950649047494281851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282080128620121021374570762717087950649047494281851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282080128620121021374570762717087950649047494281851 + (16295333799687142138924654591955092457167127732 : Int) * 7) * (282080128620121021374570762717087950649047494281851 : Int) = (40313456565245547338506176471318805185178237739425 : Int) * 7 * 282080128620121021374570762717087950649047494281851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH4)) = N3.frac (40313456565245547338506176471318805185178237739425) (282080128620121021374570762717087950649047494281851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282080128620121021374570762717087950649047494281851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282080128620121021374570762717087950649047494281851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40313456565245547338506176471318805185178237739425 : Int) * 282080128620121021374570762717087950649047494281851 = (40313456565245547338506176471318805185178237739425 : Int) * 282080128620121021374570762717087950649047494281851 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH4)) = q11EdgeS002G034082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 3 2 q11EdgeS002G034082F00LogH4 q11EdgeS002G034082F00LogH3 q11EdgeS002G034082F00LogH4_exact hBridge32
theorem q11EdgeS002G034082F00LogH2_exact : hsum (q11EdgeS002G034082F00LogY ^ 2) 2 4 = q11EdgeS002G034082F00LogH2 := by
  have hBridge1 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt2 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge6 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge8 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogH2 = N3.frac (1428971762646030689140268612835913356002665062734843772014363768463462766496) (7142206476849433814910626290349164908200834626584034514444717993026897261855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F00LogH3 = N3.frac (40313456565245547338506176471318805185178237739425) (282080128620121021374570762717087950649047494281851) := rfl
  have hInt19 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282080128620121021374570762717087950649047494281851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1428441295369886762982125258069832981640166925316806902888943598605379452371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2631713186317270124169 : Int) * (40313456565245547338506176471318805185178237739425 : Int) * (1428441295369886762982125258069832981640166925316806902888943598605379452371 : Int) = (106093455228785231628670953216074872499627483607373825084033971616662825 : Int) * 5063955771565806073808521 * 282080128620121021374570762717087950649047494281851 := rfl
  have hBridge23 : ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH3) = N3.frac (106093455228785231628670953216074872499627483607373825084033971616662825) (1428441295369886762982125258069832981640166925316806902888943598605379452371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1428441295369886762982125258069832981640166925316806902888943598605379452371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7142206476849433814910626290349164908200834626584034514444717993026897261855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1428441295369886762982125258069832981640166925316806902888943598605379452371 + (106093455228785231628670953216074872499627483607373825084033971616662825 : Int) * 5) * (7142206476849433814910626290349164908200834626584034514444717993026897261855 : Int) = (1428971762646030689140268612835913356002665062734843772014363768463462766496 : Int) * 5 * 1428441295369886762982125258069832981640166925316806902888943598605379452371 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH3)) = N3.frac (1428971762646030689140268612835913356002665062734843772014363768463462766496) (7142206476849433814910626290349164908200834626584034514444717993026897261855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7142206476849433814910626290349164908200834626584034514444717993026897261855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7142206476849433814910626290349164908200834626584034514444717993026897261855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1428971762646030689140268612835913356002665062734843772014363768463462766496 : Int) * 7142206476849433814910626290349164908200834626584034514444717993026897261855 = (1428971762646030689140268612835913356002665062734843772014363768463462766496 : Int) * 7142206476849433814910626290349164908200834626584034514444717993026897261855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH3)) = q11EdgeS002G034082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 2 3 q11EdgeS002G034082F00LogH3 q11EdgeS002G034082F00LogH2 q11EdgeS002G034082F00LogH3_exact hBridge32
theorem q11EdgeS002G034082F00LogH1_exact : hsum (q11EdgeS002G034082F00LogY ^ 2) 1 5 = q11EdgeS002G034082F00LogH1 := by
  have hBridge1 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt2 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge6 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge8 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogH1 = N3.frac (36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927) (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F00LogH2 = N3.frac (1428971762646030689140268612835913356002665062734843772014363768463462766496) (7142206476849433814910626290349164908200834626584034514444717993026897261855) := rfl
  have hInt19 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7142206476849433814910626290349164908200834626584034514444717993026897261855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36167817710156372070095179334194746626692675008744768492018893527490871980275073374749730246467266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2631713186317270124169 : Int) * (1428971762646030689140268612835913356002665062734843772014363768463462766496 : Int) * (36167817710156372070095179334194746626692675008744768492018893527490871980275073374749730246467266455 : Int) = (3760643830630591263739812864720719695998189514422296622408980969135759441879499814521894173041824 : Int) * 5063955771565806073808521 * 7142206476849433814910626290349164908200834626584034514444717993026897261855 := rfl
  have hBridge23 : ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH2) = N3.frac (3760643830630591263739812864720719695998189514422296622408980969135759441879499814521894173041824) (36167817710156372070095179334194746626692675008744768492018893527490871980275073374749730246467266455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36167817710156372070095179334194746626692675008744768492018893527490871980275073374749730246467266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36167817710156372070095179334194746626692675008744768492018893527490871980275073374749730246467266455 + (3760643830630591263739812864720719695998189514422296622408980969135759441879499814521894173041824 : Int) * 3) * (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 : Int) = (36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927 : Int) * 3 * 36167817710156372070095179334194746626692675008744768492018893527490871980275073374749730246467266455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH2)) = N3.frac (36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927) (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927 : Int) * 108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 = (36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927 : Int) * 108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH2)) = q11EdgeS002G034082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 1 4 q11EdgeS002G034082F00LogH2 q11EdgeS002G034082F00LogH1 q11EdgeS002G034082F00LogH2_exact hBridge32
theorem q11EdgeS002G034082F00LogH0_exact : hsum (q11EdgeS002G034082F00LogY ^ 2) 0 6 = q11EdgeS002G034082F00LogH0 := by
  have hBridge1 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt2 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge6 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge8 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F00LogH0 = N3.frac (183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276) (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F00LogH1 = N3.frac (36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927) (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365) := rfl
  have hInt19 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2631713186317270124169 : Int) * (36179099641648263843886398772788908785780669577288035381886120470398279258600711874193295928986391927 : Int) * (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) = (31737671198670719389197083069991966738754407913116205630976794840073582990543584032520485042210235651648908064996863061221 : Int) * 5063955771565806073808521 * 108503453130469116210285538002584239880078025026234305476056680582472615940825220124249190739401799365 := rfl
  have hBridge23 : ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH1) = N3.frac (31737671198670719389197083069991966738754407913116205630976794840073582990543584032520485042210235651648908064996863061221) (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 + (31737671198670719389197083069991966738754407913116205630976794840073582990543584032520485042210235651648908064996863061221 : Int) * 1) * (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) = (183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276 : Int) * 1 * 183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH1)) = N3.frac (183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276) (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276 : Int) * 183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 = (183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276 : Int) * 183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F00LogY ^ 2) * q11EdgeS002G034082F00LogH1)) = q11EdgeS002G034082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 0 5 q11EdgeS002G034082F00LogH1 q11EdgeS002G034082F00LogH0 q11EdgeS002G034082F00LogH1_exact hBridge32
theorem q11EdgeS002G034082F00LogP0_exact : (q11EdgeS002G034082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F00LogP0 := by
  have hBridge1 : q11EdgeS002G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082F00LogP1_exact : (q11EdgeS002G034082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F00LogP1 := by
  have hBridge1 : q11EdgeS002G034082F00LogP1 = N3.frac (2631713186317270124169) (5063955771565806073808521) := rfl
  have hBridge2 : q11EdgeS002G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt4 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge8 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge10 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2631713186317270124169 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 1 * 5063955771565806073808521 := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogP0 * (q11EdgeS002G034082F00LogY ^ 2)) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2631713186317270124169 : Int) * 5063955771565806073808521 = (2631713186317270124169 : Int) * 5063955771565806073808521 := rfl
  have hBridge19 : (q11EdgeS002G034082F00LogP0 * (q11EdgeS002G034082F00LogY ^ 2)) = q11EdgeS002G034082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 0 q11EdgeS002G034082F00LogP0 q11EdgeS002G034082F00LogP1 q11EdgeS002G034082F00LogP0_exact hBridge19
theorem q11EdgeS002G034082F00LogP2_exact : (q11EdgeS002G034082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F00LogP2 := by
  have hBridge1 : q11EdgeS002G034082F00LogP2 = N3.frac (6925914295036198534699489516558212677940561) (25643648056374638306779160247007995513549772207441) := rfl
  have hBridge2 : q11EdgeS002G034082F00LogP1 = N3.frac (2631713186317270124169) (5063955771565806073808521) := rfl
  have hBridge3 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt4 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge8 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge10 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge9.trans hBridge8
  have hInt11 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25643648056374638306779160247007995513549772207441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2631713186317270124169 : Int) * (2631713186317270124169 : Int) * (25643648056374638306779160247007995513549772207441 : Int) = (6925914295036198534699489516558212677940561 : Int) * 5063955771565806073808521 * 5063955771565806073808521 := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogP1 * (q11EdgeS002G034082F00LogY ^ 2)) = N3.frac (6925914295036198534699489516558212677940561) (25643648056374638306779160247007995513549772207441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25643648056374638306779160247007995513549772207441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25643648056374638306779160247007995513549772207441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6925914295036198534699489516558212677940561 : Int) * 25643648056374638306779160247007995513549772207441 = (6925914295036198534699489516558212677940561 : Int) * 25643648056374638306779160247007995513549772207441 := rfl
  have hBridge19 : (q11EdgeS002G034082F00LogP1 * (q11EdgeS002G034082F00LogY ^ 2)) = q11EdgeS002G034082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 1 q11EdgeS002G034082F00LogP1 q11EdgeS002G034082F00LogP2 q11EdgeS002G034082F00LogP1_exact hBridge19
theorem q11EdgeS002G034082F00LogP3_exact : (q11EdgeS002G034082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F00LogP3 := by
  have hBridge1 : q11EdgeS002G034082F00LogP3 = N3.frac (18227019977550043719452511917648856535147883625784257795671518809) (129858299579080614816556841642712089240015175028800627535358508964125404761) := rfl
  have hBridge2 : q11EdgeS002G034082F00LogP2 = N3.frac (6925914295036198534699489516558212677940561) (25643648056374638306779160247007995513549772207441) := rfl
  have hBridge3 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt4 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge8 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge10 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge9.trans hBridge8
  have hInt11 : (25643648056374638306779160247007995513549772207441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129858299579080614816556841642712089240015175028800627535358508964125404761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6925914295036198534699489516558212677940561 : Int) * (2631713186317270124169 : Int) * (129858299579080614816556841642712089240015175028800627535358508964125404761 : Int) = (18227019977550043719452511917648856535147883625784257795671518809 : Int) * 25643648056374638306779160247007995513549772207441 * 5063955771565806073808521 := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogP2 * (q11EdgeS002G034082F00LogY ^ 2)) = N3.frac (18227019977550043719452511917648856535147883625784257795671518809) (129858299579080614816556841642712089240015175028800627535358508964125404761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129858299579080614816556841642712089240015175028800627535358508964125404761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129858299579080614816556841642712089240015175028800627535358508964125404761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18227019977550043719452511917648856535147883625784257795671518809 : Int) * 129858299579080614816556841642712089240015175028800627535358508964125404761 = (18227019977550043719452511917648856535147883625784257795671518809 : Int) * 129858299579080614816556841642712089240015175028800627535358508964125404761 := rfl
  have hBridge19 : (q11EdgeS002G034082F00LogP2 * (q11EdgeS002G034082F00LogY ^ 2)) = q11EdgeS002G034082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 2 q11EdgeS002G034082F00LogP2 q11EdgeS002G034082F00LogP3 q11EdgeS002G034082F00LogP2_exact hBridge19
theorem q11EdgeS002G034082F00LogP4_exact : (q11EdgeS002G034082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F00LogP4 := by
  have hBridge1 : q11EdgeS002G034082F00LogP4 = N3.frac (47968288822186762922867806277780718918182362813417156982822163175130524477268248994721) (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481) := rfl
  have hBridge2 : q11EdgeS002G034082F00LogP3 = N3.frac (18227019977550043719452511917648856535147883625784257795671518809) (129858299579080614816556841642712089240015175028800627535358508964125404761) := rfl
  have hBridge3 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt4 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge8 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge10 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge9.trans hBridge8
  have hInt11 : (129858299579080614816556841642712089240015175028800627535358508964125404761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18227019977550043719452511917648856535147883625784257795671518809 : Int) * (2631713186317270124169 : Int) * (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 : Int) = (47968288822186762922867806277780718918182362813417156982822163175130524477268248994721 : Int) * 129858299579080614816556841642712089240015175028800627535358508964125404761 * 5063955771565806073808521 := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogP3 * (q11EdgeS002G034082F00LogY ^ 2)) = N3.frac (47968288822186762922867806277780718918182362813417156982822163175130524477268248994721) (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47968288822186762922867806277780718918182362813417156982822163175130524477268248994721 : Int) * 657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 = (47968288822186762922867806277780718918182362813417156982822163175130524477268248994721 : Int) * 657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 := rfl
  have hBridge19 : (q11EdgeS002G034082F00LogP3 * (q11EdgeS002G034082F00LogY ^ 2)) = q11EdgeS002G034082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 3 q11EdgeS002G034082F00LogP3 q11EdgeS002G034082F00LogP4 q11EdgeS002G034082F00LogP3_exact hBridge19
theorem q11EdgeS002G034082F00LogP5_exact : (q11EdgeS002G034082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F00LogP5 := by
  have hBridge1 : q11EdgeS002G034082F00LogP5 = N3.frac (126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849) (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601) := rfl
  have hBridge2 : q11EdgeS002G034082F00LogP4 = N3.frac (47968288822186762922867806277780718918182362813417156982822163175130524477268248994721) (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481) := rfl
  have hBridge3 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt4 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge8 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge10 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge9.trans hBridge8
  have hInt11 : (657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47968288822186762922867806277780718918182362813417156982822163175130524477268248994721 : Int) * (2631713186317270124169 : Int) * (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 : Int) = (126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849 : Int) * 657596685639206764910821442439904484121685000158995790763979882318015854186819515904540549935768481 * 5063955771565806073808521 := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogP4 * (q11EdgeS002G034082F00LogY ^ 2)) = N3.frac (126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849) (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849 : Int) * 3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 = (126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849 : Int) * 3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 := rfl
  have hBridge19 : (q11EdgeS002G034082F00LogP4 * (q11EdgeS002G034082F00LogY ^ 2)) = q11EdgeS002G034082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 4 q11EdgeS002G034082F00LogP4 q11EdgeS002G034082F00LogP5 q11EdgeS002G034082F00LogP4_exact hBridge19
theorem q11EdgeS002G034082F00LogP6_exact : (q11EdgeS002G034082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F00LogP6 := by
  have hBridge1 : q11EdgeS002G034082F00LogP6 = N3.frac (332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481) (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121) := rfl
  have hBridge2 : q11EdgeS002G034082F00LogP5 = N3.frac (126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849) (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601) := rfl
  have hBridge3 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hInt4 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge8 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge10 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge9.trans hBridge8
  have hInt11 : (3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126238778218424218289556755750775531060864305765631795351923731896169581648541448932223491267582341095511849 : Int) * (2631713186317270124169 : Int) * (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 : Int) = (332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481 : Int) * 3330040531605206119883410348153021801380364780918218109693479086001465804888481665741053858047439111926926447446402581026601 * 5063955771565806073808521 := rfl
  have hBridge15 : (q11EdgeS002G034082F00LogP5 * (q11EdgeS002G034082F00LogY ^ 2)) = N3.frac (332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481) (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481 : Int) * 16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 = (332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481 : Int) * 16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 := rfl
  have hBridge19 : (q11EdgeS002G034082F00LogP5 * (q11EdgeS002G034082F00LogY ^ 2)) = q11EdgeS002G034082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00LogY ^ 2) 5 q11EdgeS002G034082F00LogP5 q11EdgeS002G034082F00LogP6 q11EdgeS002G034082F00LogP5_exact hBridge19
def q11EdgeS002G034082F00LogPositive : QI := ⟨((1168254792559 : Rat) / 549755813888), ((73015924535 : Rat) / 34359738368)⟩
theorem q11EdgeS002G034082F00LogPositive_exact : logPos q11EdgeS002G034082F00LogArgument q11EdgeS002G034082F00LogK = q11EdgeS002G034082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082F00LogArgument q11EdgeS002G034082F00LogK q11EdgeS002G034082F00LogDown q11EdgeS002G034082F00LogUp q11EdgeS002G034082F00LogY q11EdgeS002G034082F00LogH0 q11EdgeS002G034082F00LogP6 q11EdgeS002G034082F00LogPositive
    q11EdgeS002G034082F00LogDown_exact q11EdgeS002G034082F00LogUp_exact q11EdgeS002G034082F00LogY_exact q11EdgeS002G034082F00LogH0_exact q11EdgeS002G034082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F00LogDown = N3.frac (1150811853763) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082F00LogUp = N3.frac (287702963441) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G034082F00LogY = N3.frac (51300225987) (2250323481539) := rfl
  have hBridge7 : q11EdgeS002G034082F00LogH0 = N3.frac (183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276) (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055) := rfl
  have hBridge8 : q11EdgeS002G034082F00LogP6 = N3.frac (332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481) (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1150811853763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150811853762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2250323481539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250323481538 rfl
  have hInt15 : (0 : Int) * 2250323481539 ≤ (51300225987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51300225987 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G034082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51300225987 : Int) * (183183966909485007312976766231486191042658817358415112238772326524920692851857035199790482677651361391632603517617138819524276 : Int) * (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 : Int) = (9397378899651710848944055745355711955358252487824853634004989854170185930552881418365065456415323713788959371330930357185945766632560412 : Int) * 2250323481539 * 183152229238286336593587569148416199075920062950501996033141349730080619268866491615757962192609151155980954609552141956463055 := rfl
  have hBridge21 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0) = N3.frac (9397378899651710848944055745355711955358252487824853634004989854170185930552881418365065456415323713788959371330930357185945766632560412) (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9397378899651710848944055745355711955358252487824853634004989854170185930552881418365065456415323713788959371330930357185945766632560412 : Int) * (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 : Int) = (18794757799303421697888111490711423910716504975649707268009979708340371861105762836730130912830647427577918742661860714371891533265120824 : Int) * 1 * 412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) = N3.frac (18794757799303421697888111490711423910716504975649707268009979708340371861105762836730130912830647427577918742661860714371891533265120824) (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37947605358295086791467833430632660829335732842846181529336918115983300574593571530917592955301441963871806066186593101034705339167851474853035387459277678979219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51300225987 : Int) * (332224257262008396254671184544941727512050519597876356035233178021517510388285737807591711488322020941532754996345669820840778481 : Int) * (37947605358295086791467833430632660829335732842846181529336918115983300574593571530917592955301441963871806066186593101034705339167851474853035387459277678979219 : Int) = (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747 : Int) * 2250323481539 * 16863177969570248583238895441391386426379192885037400791491700694460857336749786786057829824340828485783417691827093797782711659027909281562081467121 := rfl
  have hBridge31 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) = N3.frac (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747) (37947605358295086791467833430632660829335732842846181529336918115983300574593571530917592955301441963871806066186593101034705339167851474853035387459277678979219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2250323481539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (51300225987 : Int) * (51300225987 : Int) * (5063955771565806073808521 : Int) = (2631713186317270124169 : Int) * 2250323481539 * 2250323481539 := rfl
  have hBridge36 : (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) = N3.frac (2631713186317270124169) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G034082F00LogY ^ 2) = (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogY) := pow_two q11EdgeS002G034082F00LogY
  have hBridge38 : (q11EdgeS002G034082F00LogY ^ 2) = N3.frac (2631713186317270124169) (5063955771565806073808521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5063955771565806073808521 - (2631713186317270124169 : Int) * 1) * (5063955771565806073808521 : Int) = (5061324058379488803684352 : Int) * 1 * 5063955771565806073808521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2)) = N3.frac (5061324058379488803684352) (5063955771565806073808521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37947605358295086791467833430632660829335732842846181529336918115983300574593571530917592955301441963871806066186593101034705339167851474853035387459277678979219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5063955771565806073808521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37927884172345686304680054027190465531868336897360649672660198982522082439067900739164893293339796393950626828487267741134559327992926568365799786043266750742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5061324058379488803684352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747 : Int) * 5063955771565806073808521 * (37927884172345686304680054027190465531868336897360649672660198982522082439067900739164893293339796393950626828487267741134559327992926568365799786043266750742528 : Int) = (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747 : Int) * 37947605358295086791467833430632660829335732842846181529336918115983300574593571530917592955301441963871806066186593101034705339167851474853035387459277678979219 * (5061324058379488803684352 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))) = N3.frac (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747) (37927884172345686304680054027190465531868336897360649672660198982522082439067900739164893293339796393950626828487267741134559327992926568365799786043266750742528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37927884172345686304680054027190465531868336897360649672660198982522082439067900739164893293339796393950626828487267741134559327992926568365799786043266750742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747 : Int) * (18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 : Int) = (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747 : Int) * 1 * 37927884172345686304680054027190465531868336897360649672660198982522082439067900739164893293339796393950626828487267741134559327992926568365799786043266750742528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2)))) = N3.frac (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747) (18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G034082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G034082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G034082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G034082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((287702963441 : Int) * 1099511627776 - (1150811853763 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G034082F00LogUp - q11EdgeS002G034082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1150811853763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1150811853763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1150811853763 : Int) = (1 : Int) * 1099511627776 * (1150811853763 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G034082F00LogUp - q11EdgeS002G034082F00LogDown) / q11EdgeS002G034082F00LogDown) = N3.frac (1) (1150811853763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((18794757799303421697888111490711423910716504975649707268009979708340371861105762836730130912830647427577918742661860714371891533265120824 : Int) * 18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 - (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747 : Int) * 412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645) * (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) = (4323925446410452001461834389144508520562294137511760142556058949641990089811013896597761387287621586205674443939724853523051360313946866040311360840770541532449 : Int) * 412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 * 18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) = N3.frac (4323925446410452001461834389144508520562294137511760142556058949641990089811013896597761387287621586205674443939724853523051360313946866040311360840770541532449) (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G034082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4323925446410452001461834389144508520562294137511760142556058949641990089811013896597761387287621586205674443939724853523051360313946866040311360840770541532449 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320) * (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 : Int) = (19216153172149882950209203082780795929303278367613321180828300453084114284833446816299548569714120423120076471605816732149506453612350350256072784779222638873535719989561835857 : Int) * 94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) + ((q11EdgeS002G034082F00LogK : Rat) * L2.lo)) = N3.frac (19216153172149882950209203082780795929303278367613321180828300453084114284833446816299548569714120423120076471605816732149506453612350350256072784779222638873535719989561835857) (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((18794757799303421697888111490711423910716504975649707268009979708340371861105762836730130912830647427577918742661860714371891533265120824 : Int) * 18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 + (17043179475904256597356076171532492379114366921131829429891533366744049831596678467058484723579023785729176845475236220978017738420306585747 : Int) * 412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645) * (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) = (4323925446410452001632266183903551086535854899227085066347202618853308384109929230265201885603588370876259291175515091380343128768699228250091538224973607389919 : Int) * 412151762151129538997455996308335846512309750638433696341067409351496617068264772122948810915632159123598568219744106473022696890028041645 * 18963942086172843152340027013595232765934168448680324836330099491261041219533950369582446646669898196975313414243633870567279663996463284182899893021633375371264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) = N3.frac (4323925446410452001632266183903551086535854899227085066347202618853308384109929230265201885603588370876259291175515091380343128768699228250091538224973607389919) (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1150811853763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4323925446410452001632266183903551086535854899227085066347202618853308384109929230265201885603588370876259291175515091380343128768699228250091538224973607389919 : Int) * 1150811853763 + (1 : Int) * 94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320) * (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) = (4323925446492845757067454406947210961740202207117346991137380962251674842752366933896926457332435853475344809772249875256356551490578472557100299121588055886559 : Int) * 94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 * 1150811853763 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) + ((q11EdgeS002G034082F00LogUp - q11EdgeS002G034082F00LogDown) / q11EdgeS002G034082F00LogDown)) = N3.frac (4323925446492845757067454406947210961740202207117346991137380962251674842752366933896926457332435853475344809772249875256356551490578472557100299121588055886559) (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G034082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4323925446492845757067454406947210961740202207117346991137380962251674842752366933896926457332435853475344809772249875256356551490578472557100299121588055886559 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320) * (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 : Int) = (19216153172157740631091664549483762150966086640433747677340745382144086058504244596304820546980224503588579190105245814513391846029331676795617665955290416852132740939433328303 : Int) * 94819710430864215761700135067976163829670842243401624181650497456305206097669751847912233233349490984876567071218169352836398319982316420914499465108166876856320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) + ((q11EdgeS002G034082F00LogUp - q11EdgeS002G034082F00LogDown) / q11EdgeS002G034082F00LogDown)) + ((q11EdgeS002G034082F00LogK : Rat) * L2.hi)) = N3.frac (19216153172157740631091664549483762150966086640433747677340745382144086058504244596304820546980224503588579190105245814513391846029331676795617665955290416852132740939433328303) (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2336509585118 : Int) * 9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 ≤ (19216153172149882950209203082780795929303278367613321180828300453084114284833446816299548569714120423120076471605816732149506453612350350256072784779222638873535719989561835857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7566288084863210419969821478915486742995912109779750847838060099223091761898541441949884128390510089725389780989000088176474653762556199566533275974989118203275872136993964032 rfl
  have hInt114 : (19216153172149882950209203082780795929303278367613321180828300453084114284833446816299548569714120423120076471605816732149506453612350350256072784779222638873535719989561835857 : Int) * 1099511627776 < ((2336509585118 : Int)+1) * 9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1476424167836089941825616817209559398597147643962622063772590674426620428507280534512693046115628805774465934878821543525604958967690956663868665811602113796724127863006035967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) + ((q11EdgeS002G034082F00LogK : Rat) * L2.lo))) = N3.frac (2336509585118) 1099511627776 := root129_rdn_cert (2336509585118 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2336509585120 : Int)-1) * 9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 < (19216153172157740631091664549483762150966086640433747677340745382144086058504244596304820546980224503588579190105245814513391846029331676795617665955290416852132740939433328303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7163187329783473442349197450809198049589088078996488928513819718966105421616457050939470779643483909013912541710780228778060328723090579442915154338975279540854229456941744127 rfl
  have hInt118 : (19216153172157740631091664549483762150966086640433747677340745382144086058504244596304820546980224503588579190105245814513391846029331676795617665955290416852132740939433328303 : Int) * 1099511627776 ≤ (2336509585120 : Int) * 9042712252699300361795438296125046141593059753742372911610650773649712190405821976462577174506138895499855715867821631702079612730247156230401941786591232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1879524922915826919446240845315848092003971674745883983096831054683606768789364925523106394862654986485943174157041402924019284007156576787486787447615952459145770543058255872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) + ((q11EdgeS002G034082F00LogUp - q11EdgeS002G034082F00LogDown) / q11EdgeS002G034082F00LogDown)) + ((q11EdgeS002G034082F00LogK : Rat) * L2.hi))) = N3.frac (2336509585120) 1099511627776 := root129_rup_cert (2336509585120 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G034082F00LogPositive.lo = N3.frac (1168254792559) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G034082F00LogPositive.hi = N3.frac (73015924535) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2336509585118 : Int) * 549755813888 = (1168254792559 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) + ((q11EdgeS002G034082F00LogK : Rat) * L2.lo))) = q11EdgeS002G034082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2336509585120 : Int) * 34359738368 = (73015924535 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F00LogY * q11EdgeS002G034082F00LogP6) / ((1 : Rat) - (q11EdgeS002G034082F00LogY ^ 2))))) + ((q11EdgeS002G034082F00LogUp - q11EdgeS002G034082F00LogDown) / q11EdgeS002G034082F00LogDown)) + ((q11EdgeS002G034082F00LogK : Rat) * L2.hi))) = q11EdgeS002G034082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G034082F00LogValue : QI := ⟨((1168254792559 : Rat) / 549755813888), ((73015924535 : Rat) / 34359738368)⟩
theorem q11EdgeS002G034082F00LogValue_exact : logI q11EdgeS002G034082F00LogArgument = q11EdgeS002G034082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082F00LogArgument q11EdgeS002G034082F00LogK q11EdgeS002G034082F00LogPositive q11EdgeS002G034082F00LogValue q11EdgeS002G034082F00LogK_exact q11EdgeS002G034082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F00LogArgument = N3.frac (830428191395387087743666943939841731610921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (830428191395387087743666943939841731610921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 830428191395387087743666943939841731610920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F00LogPositive.lo = N3.frac (1168254792559) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G034082F00LogPositive.hi = N3.frac (73015924535) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G034082F00LogValue.lo = N3.frac (1168254792559) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G034082F00LogValue.hi = N3.frac (73015924535) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1168254792559 : Int) * 549755813888 = (1168254792559 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G034082F00LogPositive.lo = q11EdgeS002G034082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73015924535 : Int) * 34359738368 = (73015924535 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G034082F00LogPositive.hi = q11EdgeS002G034082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082F00AtanMagnitude : Rat := ((43290353234931850841 : Rat) / 3000406662500000000)
def q11EdgeS002G034082F00AtanReduced : Rat := ((3000406662500000000 : Rat) / 43290353234931850841)
def q11EdgeS002G034082F00AtanRatio : Rat := ((3000406662500000000 : Rat) / 43290353234931850841)
def q11EdgeS002G034082F00AtanDown : Rat := ((76205938897 : Rat) / 1099511627776)
def q11EdgeS002G034082F00AtanUp : Rat := ((38102969449 : Rat) / 549755813888)
def q11EdgeS002G034082F00AtanIndex : Nat := 0
theorem q11EdgeS002G034082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082F00AtanArgument = q11EdgeS002G034082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082F00AtanArgument = N3.frac (43290353234931850841) (3000406662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3000406662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000406662499999999 rfl
  have hInt5 : (0 : Int) * 3000406662500000000 ≤ (43290353234931850841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43290353234931850841 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082F00AtanMagnitude = N3.frac (43290353234931850841) (3000406662500000000) := rfl
  have hInt8 : (3000406662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3000406662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43290353234931850841 : Int) * 3000406662500000000 = (43290353234931850841 : Int) * 3000406662500000000 := rfl
  have hBridge11 : q11EdgeS002G034082F00AtanArgument = q11EdgeS002G034082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082F00AtanMagnitude = q11EdgeS002G034082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G034082F00AtanMagnitude = N3.frac (43290353234931850841) (3000406662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3000406662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000406662499999999 rfl
  have hInt5 : (1 : Int) * 3000406662500000000 < (43290353234931850841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40289946572431850840 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3000406662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3000406662500000000 * (43290353234931850841 : Int) = (3000406662500000000 : Int) * 1 * (43290353234931850841 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082F00AtanMagnitude) = N3.frac (3000406662500000000) (43290353234931850841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082F00AtanReduced = N3.frac (3000406662500000000) (43290353234931850841) := rfl
  have hInt14 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3000406662500000000 : Int) * 43290353234931850841 = (3000406662500000000 : Int) * 43290353234931850841 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082F00AtanMagnitude) = q11EdgeS002G034082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082F00AtanIndex_exact : atIdx q11EdgeS002G034082F00AtanReduced = q11EdgeS002G034082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G034082F00AtanReduced = N3.frac (3000406662500000000) (43290353234931850841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (43290353234931850841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43290353234931850840 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3000406662500000000 : Int) * 8 < (1 : Int) * 43290353234931850841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19287099934931850840 rfl
  have hBridge13 : q11EdgeS002G034082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082F00AtanIndex]
theorem q11EdgeS002G034082F00AtanRatio_exact : (q11EdgeS002G034082F00AtanReduced - (q11EdgeS002G034082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082F00AtanReduced * ((q11EdgeS002G034082F00AtanIndex : Rat) / 4)) = q11EdgeS002G034082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G034082F00AtanReduced = N3.frac (3000406662500000000) (43290353234931850841) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3000406662500000000 : Int) * 1 - (0 : Int) * 43290353234931850841) * (43290353234931850841 : Int) = (3000406662500000000 : Int) * 43290353234931850841 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082F00AtanReduced - ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3000406662500000000) (43290353234931850841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3000406662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 43290353234931850841 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082F00AtanReduced * ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082F00AtanReduced * ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3000406662500000000 : Int) * 1 * (43290353234931850841 : Int) = (3000406662500000000 : Int) * 43290353234931850841 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F00AtanReduced - ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F00AtanReduced * ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3000406662500000000) (43290353234931850841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082F00AtanRatio = N3.frac (3000406662500000000) (43290353234931850841) := rfl
  have hInt35 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (43290353234931850841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3000406662500000000 : Int) * 43290353234931850841 = (3000406662500000000 : Int) * 43290353234931850841 := rfl
  have hBridge38 : ((q11EdgeS002G034082F00AtanReduced - ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F00AtanReduced * ((q11EdgeS002G034082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082F00AtanDown_exact : rdn q11EdgeS002G034082F00AtanRatio = q11EdgeS002G034082F00AtanDown := by
  have hBridge1 : q11EdgeS002G034082F00AtanRatio = N3.frac (3000406662500000000) (43290353234931850841) := rfl
  have hInt2 : 0 < (43290353234931850841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76205938897 : Int) * 43290353234931850841 ≤ (3000406662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24567546451635937623 rfl
  have hInt4 : (3000406662500000000 : Int) * 1099511627776 < ((76205938897 : Int)+1) * 43290353234931850841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18722806783295913217 rfl
  have hBridge5 : (rdn q11EdgeS002G034082F00AtanRatio) = N3.frac (76205938897) 1099511627776 := root129_rdn_cert (76205938897 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76205938897 : Int) * 1099511627776 = (76205938897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082F00AtanRatio) = q11EdgeS002G034082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082F00AtanUp_exact : rup q11EdgeS002G034082F00AtanRatio = q11EdgeS002G034082F00AtanUp := by
  have hBridge1 : q11EdgeS002G034082F00AtanRatio = N3.frac (3000406662500000000) (43290353234931850841) := rfl
  have hInt2 : 0 < (43290353234931850841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76205938898 : Int)-1) * 43290353234931850841 < (3000406662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24567546451635937622 rfl
  have hInt4 : (3000406662500000000 : Int) * 1099511627776 ≤ (76205938898 : Int) * 43290353234931850841 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18722806783295913218 rfl
  have hBridge5 : (rup q11EdgeS002G034082F00AtanRatio) = N3.frac (76205938898) 1099511627776 := root129_rup_cert (76205938898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F00AtanUp = N3.frac (38102969449) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76205938898 : Int) * 549755813888 = (38102969449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082F00AtanRatio) = q11EdgeS002G034082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082F00AtanH0 : Rat := ((812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G034082F00AtanH1 : Rat := ((223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G034082F00AtanH2 : Rat := ((110930851470917690607448346512640669139971055820302368372155689308070896783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G034082F00AtanH3 : Rat := ((13104563343485215867363232728403179702930424658269 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G034082F00AtanH4 : Rat := ((1204174355422941931234405 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G034082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F00AtanP1 : Rat := ((5807345123173297576609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G034082F00AtanP2 : Rat := ((33725257379644682801726022105872552223938881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G034082F00AtanP3 : Rat := ((195854208971443813515892807473760775890575540553245764553831234529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G034082F00AtanP4 : Rat := ((1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G034082F00AtanP5 : Rat := ((6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G034082F00AtanP6 : Rat := ((38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G034082F00AtanH6_exact : hsum (-q11EdgeS002G034082F00AtanDown ^ 2) 6 0 = q11EdgeS002G034082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge8 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (-5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082F00AtanH5_exact : hsum (-q11EdgeS002G034082F00AtanDown ^ 2) 5 1 = q11EdgeS002G034082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge8 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (-5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5807345123173297576609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH6)) = q11EdgeS002G034082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F00AtanDown ^ 2) 5 0 q11EdgeS002G034082F00AtanH6 q11EdgeS002G034082F00AtanH5 q11EdgeS002G034082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70777e78e1aa39d8 : q11EdgeS002G034082F00AtanH4 = N3.frac (1204174355422941931234405) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanH4_exact : hsum (-q11EdgeS002G034082F00AtanDown ^ 2) 4 2 = q11EdgeS002G034082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge8 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (-5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F00AtanH4 = N3.frac (1204174355422941931234405) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70777e78e1aa39d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5807345123173297576609 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-527940465743027052419 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH5) = N3.frac (-527940465743027052419) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-527940465743027052419 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204174355422941931234405 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH5)) = N3.frac (1204174355422941931234405) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204174355422941931234405 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204174355422941931234405 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH5)) = q11EdgeS002G034082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F00AtanDown ^ 2) 4 1 q11EdgeS002G034082F00AtanH5 q11EdgeS002G034082F00AtanH4 q11EdgeS002G034082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_54b6a49a75ecdc3e : q11EdgeS002G034082F00AtanH3 = N3.frac (13104563343485215867363232728403179702930424658269) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanH3_exact : hsum (-q11EdgeS002G034082F00AtanDown ^ 2) 3 3 = q11EdgeS002G034082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge8 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (-5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F00AtanH3 = N3.frac (13104563343485215867363232728403179702930424658269) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54b6a49a75ecdc3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F00AtanH4 = N3.frac (1204174355422941931234405) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70777e78e1aa39d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5807345123173297576609 : Int) * (1204174355422941931234405 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-6993056070415770924275823720481067710424032645 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH4) = N3.frac (-6993056070415770924275823720481067710424032645) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-6993056070415770924275823720481067710424032645 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13104563343485215867363232728403179702930424658269 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH4)) = N3.frac (13104563343485215867363232728403179702930424658269) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13104563343485215867363232728403179702930424658269 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13104563343485215867363232728403179702930424658269 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH4)) = q11EdgeS002G034082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F00AtanDown ^ 2) 3 2 q11EdgeS002G034082F00AtanH4 q11EdgeS002G034082F00AtanH3 q11EdgeS002G034082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_63cc9140e0b8389a : q11EdgeS002G034082F00AtanH2 = N3.frac (110930851470917690607448346512640669139971055820302368372155689308070896783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanH2_exact : hsum (-q11EdgeS002G034082F00AtanDown ^ 2) 2 4 = q11EdgeS002G034082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge8 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (-5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F00AtanH2 = N3.frac (110930851470917690607448346512640669139971055820302368372155689308070896783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63cc9140e0b8389a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F00AtanH3 = N3.frac (13104563343485215867363232728403179702930424658269) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54b6a49a75ecdc3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5807345123173297576609 : Int) * (13104563343485215867363232728403179702930424658269 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-76102722024104431259879206832639471432085936572325197901100274672829821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH3) = N3.frac (-76102722024104431259879206832639471432085936572325197901100274672829821) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-76102722024104431259879206832639471432085936572325197901100274672829821 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110930851470917690607448346512640669139971055820302368372155689308070896783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH3)) = N3.frac (110930851470917690607448346512640669139971055820302368372155689308070896783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110930851470917690607448346512640669139971055820302368372155689308070896783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110930851470917690607448346512640669139971055820302368372155689308070896783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH3)) = q11EdgeS002G034082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F00AtanDown ^ 2) 2 3 q11EdgeS002G034082F00AtanH3 q11EdgeS002G034082F00AtanH2 q11EdgeS002G034082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0372f855f45fe557 : q11EdgeS002G034082F00AtanH1 = N3.frac (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanH1_exact : hsum (-q11EdgeS002G034082F00AtanDown ^ 2) 1 5 = q11EdgeS002G034082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge8 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (-5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F00AtanH1 = N3.frac (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0372f855f45fe557
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F00AtanH2 = N3.frac (110930851470917690607448346512640669139971055820302368372155689308070896783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63cc9140e0b8389a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5807345123173297576609 : Int) * (110930851470917690607448346512640669139971055820302368372155689308070896783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-644213739299095274614671021418175487357252239726366879541449256320446556161332057746255274148847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH2) = N3.frac (-644213739299095274614671021418175487357252239726366879541449256320446556161332057746255274148847) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-644213739299095274614671021418175487357252239726366879541449256320446556161332057746255274148847 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH2)) = N3.frac (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH2)) = q11EdgeS002G034082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F00AtanDown ^ 2) 1 4 q11EdgeS002G034082F00AtanH2 q11EdgeS002G034082F00AtanH1 q11EdgeS002G034082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_302082ac7457c836 : q11EdgeS002G034082F00AtanH0 = N3.frac (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanH0_exact : hsum (-q11EdgeS002G034082F00AtanDown ^ 2) 0 6 = q11EdgeS002G034082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge8 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (-5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F00AtanH0 = N3.frac (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_302082ac7457c836
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F00AtanH1 = N3.frac (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0372f855f45fe557
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-5807345123173297576609 : Int) * (223634425032396463376862608126384796545926722607722173964897919565012624650805925694664763854191633 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1298722287585552022498532571762733426512184513284959823912019532076392269691969865878887005270248791466550527625584312497 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH1) = N3.frac (-1298722287585552022498532571762733426512184513284959823912019532076392269691969865878887005270248791466550527625584312497) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1298722287585552022498532571762733426512184513284959823912019532076392269691969865878887005270248791466550527625584312497 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH1)) = N3.frac (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F00AtanDown ^ 2)) * q11EdgeS002G034082F00AtanH1)) = q11EdgeS002G034082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F00AtanDown ^ 2) 0 5 q11EdgeS002G034082F00AtanH1 q11EdgeS002G034082F00AtanH0 q11EdgeS002G034082F00AtanH1_exact hBridge33
theorem q11EdgeS002G034082F00AtanP0_exact : (q11EdgeS002G034082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8668f7f57b28ee6b : q11EdgeS002G034082F00AtanP1 = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanP1_exact : (q11EdgeS002G034082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G034082F00AtanP1 = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8668f7f57b28ee6b
  have hBridge2 : q11EdgeS002G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge10 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5807345123173297576609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00AtanP0 * (q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5807345123173297576609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5807345123173297576609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F00AtanP0 * (q11EdgeS002G034082F00AtanDown ^ 2)) = q11EdgeS002G034082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00AtanDown ^ 2) 0 q11EdgeS002G034082F00AtanP0 q11EdgeS002G034082F00AtanP1 q11EdgeS002G034082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8370c9f033b422d8 : q11EdgeS002G034082F00AtanP2 = N3.frac (33725257379644682801726022105872552223938881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanP2_exact : (q11EdgeS002G034082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G034082F00AtanP2 = N3.frac (33725257379644682801726022105872552223938881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8370c9f033b422d8
  have hBridge2 : q11EdgeS002G034082F00AtanP1 = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8668f7f57b28ee6b
  have hBridge3 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge10 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5807345123173297576609 : Int) * (5807345123173297576609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33725257379644682801726022105872552223938881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00AtanP1 * (q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (33725257379644682801726022105872552223938881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33725257379644682801726022105872552223938881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33725257379644682801726022105872552223938881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F00AtanP1 * (q11EdgeS002G034082F00AtanDown ^ 2)) = q11EdgeS002G034082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00AtanDown ^ 2) 1 q11EdgeS002G034082F00AtanP1 q11EdgeS002G034082F00AtanP2 q11EdgeS002G034082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b0c3d15f8cddf7a : q11EdgeS002G034082F00AtanP3 = N3.frac (195854208971443813515892807473760775890575540553245764553831234529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanP3_exact : (q11EdgeS002G034082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G034082F00AtanP3 = N3.frac (195854208971443813515892807473760775890575540553245764553831234529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b0c3d15f8cddf7a
  have hBridge2 : q11EdgeS002G034082F00AtanP2 = N3.frac (33725257379644682801726022105872552223938881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8370c9f033b422d8
  have hBridge3 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge10 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33725257379644682801726022105872552223938881 : Int) * (5807345123173297576609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (195854208971443813515892807473760775890575540553245764553831234529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00AtanP2 * (q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (195854208971443813515892807473760775890575540553245764553831234529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195854208971443813515892807473760775890575540553245764553831234529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (195854208971443813515892807473760775890575540553245764553831234529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F00AtanP2 * (q11EdgeS002G034082F00AtanDown ^ 2)) = q11EdgeS002G034082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00AtanDown ^ 2) 2 q11EdgeS002G034082F00AtanP2 q11EdgeS002G034082F00AtanP3 q11EdgeS002G034082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27c3d7391345db90 : q11EdgeS002G034082F00AtanP4 = N3.frac (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanP4_exact : (q11EdgeS002G034082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G034082F00AtanP4 = N3.frac (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27c3d7391345db90
  have hBridge2 : q11EdgeS002G034082F00AtanP3 = N3.frac (195854208971443813515892807473760775890575540553245764553831234529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b0c3d15f8cddf7a
  have hBridge3 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge10 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195854208971443813515892807473760775890575540553245764553831234529 : Int) * (5807345123173297576609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00AtanP3 * (q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F00AtanP3 * (q11EdgeS002G034082F00AtanDown ^ 2)) = q11EdgeS002G034082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00AtanDown ^ 2) 3 q11EdgeS002G034082F00AtanP3 q11EdgeS002G034082F00AtanP4 q11EdgeS002G034082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4c2de7704f891bc9 : q11EdgeS002G034082F00AtanP5 = N3.frac (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanP5_exact : (q11EdgeS002G034082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G034082F00AtanP5 = N3.frac (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c2de7704f891bc9
  have hBridge2 : q11EdgeS002G034082F00AtanP4 = N3.frac (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27c3d7391345db90
  have hBridge3 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge10 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1137392985323278136473465457839632135779045992912216807542225784933429697137246423532161 : Int) * (5807345123173297576609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00AtanP4 * (q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F00AtanP4 * (q11EdgeS002G034082F00AtanDown ^ 2)) = q11EdgeS002G034082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00AtanDown ^ 2) 4 q11EdgeS002G034082F00AtanP4 q11EdgeS002G034082F00AtanP5 q11EdgeS002G034082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9229fccf860a0c59 : q11EdgeS002G034082F00AtanP6 = N3.frac (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanP6_exact : (q11EdgeS002G034082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G034082F00AtanP6 = N3.frac (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9229fccf860a0c59
  have hBridge2 : q11EdgeS002G034082F00AtanP5 = N3.frac (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c2de7704f891bc9
  have hBridge3 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76205938897 : Int) * (76205938897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5807345123173297576609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F00AtanDown ^ 2) = (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanDown) := pow_two q11EdgeS002G034082F00AtanDown
  have hBridge10 : (q11EdgeS002G034082F00AtanDown ^ 2) = N3.frac (5807345123173297576609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6605233606448657312230308050980474937106195462218002357252613891915066113300231270253445247070178931272822049 : Int) * (5807345123173297576609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F00AtanP5 * (q11EdgeS002G034082F00AtanDown ^ 2)) = N3.frac (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F00AtanP5 * (q11EdgeS002G034082F00AtanDown ^ 2)) = q11EdgeS002G034082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F00AtanDown ^ 2) 5 q11EdgeS002G034082F00AtanP5 q11EdgeS002G034082F00AtanP6 q11EdgeS002G034082F00AtanP5_exact hBridge19
def q11EdgeS002G034082F00AtanSeries : QI := ⟨((972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Rat) / (4095 * 2 ^ 520)), ((972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G034082F00AtanShifted : QI := ⟨((972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Rat) / (4095 * 2 ^ 520)), ((972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G034082F00AtanPositive : QI := ⟨((402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937 : Rat) / (78105926513671875 * 2 ^ 520)), ((402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G034082F00AtanValue : QI := ⟨((825512280431 : Rat) / 549755813888), ((51594517527 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_a28c33d81e93cee9 : q11EdgeS002G034082F00AtanSeries.lo = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc2148682f366865 : q11EdgeS002G034082F00AtanSeries.hi = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanSeries_exact : atser q11EdgeS002G034082F00AtanRatio = q11EdgeS002G034082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082F00AtanRatio q11EdgeS002G034082F00AtanDown q11EdgeS002G034082F00AtanUp q11EdgeS002G034082F00AtanH0 q11EdgeS002G034082F00AtanP6 q11EdgeS002G034082F00AtanSeries
    q11EdgeS002G034082F00AtanDown_exact q11EdgeS002G034082F00AtanUp_exact q11EdgeS002G034082F00AtanH0_exact q11EdgeS002G034082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F00AtanDown = N3.frac (76205938897) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082F00AtanUp = N3.frac (38102969449) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G034082F00AtanH0 = N3.frac (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_302082ac7457c836
  have hBridge7 : q11EdgeS002G034082F00AtanP6 = N3.frac (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9229fccf860a0c59
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (76205938897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76205938897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (76205938897 : Int) * (812109989309790653719116006609186006987345140227920446717745677778227608665613006442459399277973168110842948643789876100943 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (61887604222985229761180640200514277007385038808458802215949471326353463862930132474002528327780549167060406667511960316655662862079871 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanH0) = N3.frac (61887604222985229761180640200514277007385038808458802215949471326353463862930132474002528327780549167060406667511960316655662862079871) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76205938897 : Int) * (38358871171829982369012845259640516336343854283572812117075723392779935765996312317569386931894697465814906574848606651916201851841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2923173792678370424085580192064281288112950059915421431044333787192261315951099866800021160089717615518191516754676475541513826285713492959377 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanP6) = N3.frac (2923173792678370424085580192064281288112950059915421431044333787192261315951099866800021160089717615518191516754676475541513826285713492959377) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2923173792678370424085580192064281288112950059915421431044333787192261315951099866800021160089717615518191516754676475541513826285713492959377 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2923173792678370424085580192064281288112950059915421431044333787192261315951099866800021160089717615518191516754676475541513826285713492959377 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanP6) / (13 : Rat)) = N3.frac (2923173792678370424085580192064281288112950059915421431044333787192261315951099866800021160089717615518191516754676475541513826285713492959377) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((61887604222985229761180640200514277007385038808458802215949471326353463862930132474002528327780549167060406667511960316655662862079871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2923173792678370424085580192064281288112950059915421431044333787192261315951099866800021160089717615518191516754676475541513826285713492959377 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanH0) - ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanP6) / (13 : Rat))) = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((61887604222985229761180640200514277007385038808458802215949471326353463862930132474002528327780549167060406667511960316655662862079871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2923173792678370424085580192064281288112950059915421431044333787192261315951099866800021160089717615518191516754676475541513826285713492959377 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (972627794570357580886451168851358585058098447361252865312038851473593939466026670657288103671963349079118342868784610373552824151940162520941150356382978986603 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanH0) + ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanP6) / (13 : Rat))) = N3.frac (972627794570357580886451168851358585058098447361252865312038851473593939466026670657288103671963349079118342868784610373552824151940162520941150356382978986603) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38102969449 : Int) * 1099511627776 - (76205938897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G034082F00AtanUp - q11EdgeS002G034082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((972627794570357580886451168851358585058098447361252865312038851473593939466026670657288103671963349079118342868784610373552824151940162520941150356382978986603 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanH0) + ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F00AtanUp - q11EdgeS002G034082F00AtanDown)) = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082F00AtanSeries.lo = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a28c33d81e93cee9
  have hBridge52 : q11EdgeS002G034082F00AtanSeries.hi = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc2148682f366865
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanH0) - ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanP6) / (13 : Rat))) = q11EdgeS002G034082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanH0) + ((q11EdgeS002G034082F00AtanDown * q11EdgeS002G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F00AtanUp - q11EdgeS002G034082F00AtanDown)) = q11EdgeS002G034082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c1399ec5a37de0a : q11EdgeS002G034082F00AtanShifted.lo = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76ef7ebd7b283e56 : q11EdgeS002G034082F00AtanShifted.hi = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanShifted_exact : atanS q11EdgeS002G034082F00AtanReduced = q11EdgeS002G034082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082F00AtanReduced q11EdgeS002G034082F00AtanRatio q11EdgeS002G034082F00AtanIndex q11EdgeS002G034082F00AtanSeries q11EdgeS002G034082F00AtanShifted
    q11EdgeS002G034082F00AtanIndex_exact q11EdgeS002G034082F00AtanRatio_exact q11EdgeS002G034082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F00AtanSeries.lo = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a28c33d81e93cee9
  have hBridge5 : q11EdgeS002G034082F00AtanSeries.hi = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc2148682f366865
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082F00AtanSeries.lo) = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082F00AtanSeries.hi) = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082F00AtanShifted.lo = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c1399ec5a37de0a
  have hBridge17 : q11EdgeS002G034082F00AtanShifted.hi = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76ef7ebd7b283e56
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082F00AtanSeries.lo) = q11EdgeS002G034082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082F00AtanSeries.hi) = q11EdgeS002G034082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ec52c740037a42f1 : q11EdgeS002G034082F00AtanPositive.lo = N3.frac (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_321a3114d4cc8178 : q11EdgeS002G034082F00AtanPositive.hi = N3.frac (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F00AtanPositive_exact : atanP q11EdgeS002G034082F00AtanMagnitude = q11EdgeS002G034082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082F00AtanMagnitude q11EdgeS002G034082F00AtanReduced q11EdgeS002G034082F00AtanShifted q11EdgeS002G034082F00AtanPositive
    q11EdgeS002G034082F00AtanReduced_exact q11EdgeS002G034082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F00AtanMagnitude = N3.frac (43290353234931850841) (3000406662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3000406662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000406662499999999 rfl
  have hInt7 : (1 : Int) * 3000406662500000000 < (43290353234931850841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40289946572431850840 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082F00AtanShifted.lo = N3.frac (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c1399ec5a37de0a
  have hBridge24 : q11EdgeS002G034082F00AtanShifted.hi = N3.frac (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76ef7ebd7b283e56
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (972627794583141141199995157038866225714101463383293374706251908336362187215692567927755043886356002571163342490684101656494984272697021981347835884712237257323 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F00AtanShifted.hi) = N3.frac (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (972627794570355739286961781477991411142577446864041354153501104758092381535740739532659054479047265065787486346686833912897268705760571367230590356882414579093 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F00AtanShifted.lo) = N3.frac (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082F00AtanPositive.lo = N3.frac (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec52c740037a42f1
  have hBridge46 : q11EdgeS002G034082F00AtanPositive.hi = N3.frac (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_321a3114d4cc8178
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F00AtanShifted.hi) = q11EdgeS002G034082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F00AtanShifted.lo) = q11EdgeS002G034082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082F00AtanValue_exact : atanI q11EdgeS002G034082F00AtanArgument = q11EdgeS002G034082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082F00AtanArgument q11EdgeS002G034082F00AtanMagnitude q11EdgeS002G034082F00AtanPositive q11EdgeS002G034082F00AtanValue
    q11EdgeS002G034082F00AtanMagnitude_exact q11EdgeS002G034082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F00AtanArgument = N3.frac (43290353234931850841) (3000406662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3000406662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000406662499999999 rfl
  have hInt7 : (0 : Int) * 3000406662500000000 ≤ (43290353234931850841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43290353234931850841 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F00AtanPositive.lo = N3.frac (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec52c740037a42f1
  have hBridge10 : q11EdgeS002G034082F00AtanPositive.hi = N3.frac (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_321a3114d4cc8178
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1651024560862 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127720989482146556839443876249861824640421470145749653351644788310181299295751276494710435325963558928304390433215701791906051396218387054474633278000262603646613522703450112 rfl
  have hInt13 : (402564469393309485236485929995273853719671862040083817745327726568795426093519659828969626720434803991217421839588725254789803715271296371011155307649520227035930688910999937 : Int) * 1099511627776 < ((1651024560862 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140369701304547462314636359920318545926121513425177352907036774736892058629791569550229385235527991542353228996831468023748841914889626636592973131569631796353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G034082F00AtanPositive.lo) = N3.frac (1651024560862) 1099511627776 := root129_rdn_cert (1651024560862 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1651024560864 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127759612096514393020112166371421212105630277602959955306427909480138835182169865652913375849729611866242996235696986266111716110445498254980642339503567376898041201645584383 rfl
  have hInt17 : (402564469393553347426414208758214488094836871079959759663024615444060297591792129312507453024819841248201761753248181674737957908287477094168509316895906217546131697033068159 : Int) * 1099511627776 ≤ (1651024560864 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140331078690179626133968069798759158460912705967967050952253653566934522743372980392026444711761938604414623194350183549543177200662515436086964070066327023101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G034082F00AtanPositive.hi) = N3.frac (1651024560864) 1099511627776 := root129_rup_cert (1651024560864 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082F00AtanValue.lo = N3.frac (825512280431) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G034082F00AtanValue.hi = N3.frac (51594517527) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651024560862 : Int) * 549755813888 = (825512280431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082F00AtanPositive.lo) = q11EdgeS002G034082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651024560864 : Int) * 34359738368 = (51594517527 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082F00AtanPositive.hi) = q11EdgeS002G034082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082F00 : EV := ⟨⟨((528774028767 : Rat) / 1099511627776), ((528774028771 : Rat) / 1099511627776)⟩, ⟨((1168254792559 : Rat) / 1099511627776), ((73015924535 : Rat) / 68719476736)⟩, ⟨((825512280431 : Rat) / 549755813888), ((51594517527 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G034082F00AtU_exact : edge q11EdgeS002G034082F00U q11EdgeS002G034082Y = q11EdgeS002G034082F00 := by
  refine q11Edge082_exact q11EdgeS002G034082F00U q11EdgeS002G034082Y q11EdgeS002G034082F00LogArgument q11EdgeS002G034082F00AtanArgument q11EdgeS002G034082F00LogValue q11EdgeS002G034082F00AtanValue q11EdgeS002G034082F00
    q11EdgeS002G034082F00LogArgument_exact q11EdgeS002G034082F00AtanArgument_exact q11EdgeS002G034082F00LogValue_exact q11EdgeS002G034082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F00U = N3.frac (909097417933568867661) (314922578426440445000) := rfl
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
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (909097417933568867661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909097417933568867661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082F00LogValue.lo = N3.frac (1168254792559) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G034082F00LogValue.hi = N3.frac (73015924535) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1168254792559 : Int) * (1099511627776 : Int) = (1168254792559 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.lo) = N3.frac (1168254792559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (73015924535 : Int) * (68719476736 : Int) = (73015924535 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.hi) = N3.frac (73015924535) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082F00AtanValue.lo = N3.frac (825512280431) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G034082F00AtanValue.hi = N3.frac (51594517527) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1168254792559 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68743164783 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.lo) - (1 : Rat)) = N3.frac (68743164783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (909097417933568867661 : Int) * (68743164783 : Int) * (346261036829070554359471800320000 : Int) = (62494233604807144016898842782563 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.lo) - (1 : Rat))) = N3.frac (62494233604807144016898842782563) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (825512280431 : Int) * (1082065740090845482373349376 : Int) = (325089521686222226264296875 : Int) * 62984515685288089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.lo) = N3.frac (325089521686222226264296875) (1082065740090845482373349376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((62494233604807144016898842782563 : Int) * 1082065740090845482373349376 + (325089521686222226264296875 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (166522880544398256421473842782563 : Int) * 346261036829070554359471800320000 * 1082065740090845482373349376 := rfl
  have hBridge57 : ((q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.lo)) = N3.frac (166522880544398256421473842782563) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((73015924535 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (4296447799 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.hi) - (1 : Rat)) = N3.frac (4296447799) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21641314801816909647466987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (909097417933568867661 : Int) * (4296447799 : Int) * (21641314801816909647466987520000 : Int) = (3905889600357265089677025728139 : Int) * 314922578426440445000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.hi) - (1 : Rat))) = N3.frac (3905889600357265089677025728139) (21641314801816909647466987520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67629108755677842648334336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (51594517527 : Int) * (67629108755677842648334336 : Int) = (20318095105413501852421875 : Int) * 62984515685288089 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.hi) = N3.frac (20318095105413501852421875) (67629108755677842648334336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21641314801816909647466987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67629108755677842648334336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21641314801816909647466987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3905889600357265089677025728139 : Int) * 67629108755677842648334336 + (20318095105413501852421875 : Int) * 21641314801816909647466987520000) * (21641314801816909647466987520000 : Int) = (10407680034089585682452025728139 : Int) * 21641314801816909647466987520000 * 67629108755677842648334336 := rfl
  have hBridge77 : ((q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.hi)) = N3.frac (10407680034089585682452025728139) (21641314801816909647466987520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (528774028767 : Int) * 346261036829070554359471800320000 ≤ (166522880544398256421473842782563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173528183642970597528793553829888 rfl
  have hInt80 : (166522880544398256421473842782563 : Int) * 1099511627776 < ((528774028767 : Int)+1) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172732853186099956830678246490111 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.lo))) = N3.frac (528774028767) 1099511627776 := root129_rdn_cert (528774028767 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21641314801816909647466987520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((528774028771 : Int)-1) * 21641314801816909647466987520000 < (10407680034089585682452025728139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17054093720051230849032586788863 rfl
  have hInt84 : (10407680034089585682452025728139 : Int) * 1099511627776 ≤ (528774028771 : Int) * 21641314801816909647466987520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4587221081765678798434400731136 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.hi))) = N3.frac (528774028771) 1099511627776 := root129_rup_cert (528774028771 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082F00.g.lo = N3.frac (528774028767) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (528774028767 : Int) * 1099511627776 = (528774028767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.lo))) = q11EdgeS002G034082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082F00.g.hi = N3.frac (528774028771) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (528774028771 : Int) * 1099511627776 = (528774028771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F00AtanValue.hi))) = q11EdgeS002G034082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082F00.l.lo = N3.frac (1168254792559) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1168254792559 : Int) * 1099511627776 = (1168254792559 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.lo) = q11EdgeS002G034082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082F00.l.hi = N3.frac (73015924535) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (73015924535 : Int) * 68719476736 = (73015924535 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F00LogValue.hi) = q11EdgeS002G034082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082F00.a.lo = N3.frac (825512280431) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (825512280431 : Int) * 549755813888 = (825512280431 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G034082F00AtanValue.lo = q11EdgeS002G034082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082F00.a.hi = N3.frac (51594517527) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (51594517527 : Int) * 34359738368 = (51594517527 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G034082F00AtanValue.hi = q11EdgeS002G034082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082F00_exact : edge (q11EdgeS002G034082X + frequencyEdge 0) q11EdgeS002G034082Y = q11EdgeS002G034082F00 := by
  rw [q11EdgeS002G034082F00U_exact]
  exact q11EdgeS002G034082F00AtU_exact

end Li2Lean.P0.Q11Data
end
