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
def q11EdgeS002G034082P00U : Rat := ((672905484113738533911 : Rat) / 314922578426440445000)
def q11EdgeS002G034082P00LogArgument : Rat := ((456771866652249927942256439944223696955921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082P00AtanArgument : Rat := ((224301828037912844637 : Rat) / 21002846637500000000)
theorem q11EdgeS002G034082P00U_exact : q11EdgeS002G034082X - pinnedEdge 0 = q11EdgeS002G034082P00U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (8 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (672905484113738533911 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 0) = N3.frac (672905484113738533911) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P00U = N3.frac (672905484113738533911) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (672905484113738533911 : Int) * 314922578426440445000 = (672905484113738533911 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 0) = q11EdgeS002G034082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P00LogArgument_exact : q11EdgeS002G034082P00U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P00LogArgument := by
  have hBridge1 : q11EdgeS002G034082P00U = N3.frac (672905484113738533911) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (672905484113738533911 : Int) * (672905484113738533911 : Int) * (99176230402757532787585873131798025000000 : Int) = (452801790550344822434600189944223696955921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082P00U * q11EdgeS002G034082P00U) = N3.frac (452801790550344822434600189944223696955921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00U ^ 2) = (q11EdgeS002G034082P00U * q11EdgeS002G034082P00U) := pow_two q11EdgeS002G034082P00U
  have hBridge8 : (q11EdgeS002G034082P00U ^ 2) = N3.frac (452801790550344822434600189944223696955921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((452801790550344822434600189944223696955921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (456771866652249927942256439944223696955921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P00U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (456771866652249927942256439944223696955921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P00LogArgument = N3.frac (456771866652249927942256439944223696955921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (456771866652249927942256439944223696955921 : Int) * 99176230402757532787585873131798025000000 = (456771866652249927942256439944223696955921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082P00U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P00AtanArgument_exact : q11EdgeS002G034082P00U / q11EdgeS002G034082Y = q11EdgeS002G034082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P00U = N3.frac (672905484113738533911) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (672905484113738533911 : Int) * 62984515685288089 * (21002846637500000000 : Int) = (224301828037912844637 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P00U / q11EdgeS002G034082Y) = N3.frac (224301828037912844637) (21002846637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P00AtanArgument = N3.frac (224301828037912844637) (21002846637500000000) := rfl
  have hInt10 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224301828037912844637 : Int) * 21002846637500000000 = (224301828037912844637 : Int) * 21002846637500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P00U / q11EdgeS002G034082Y) = q11EdgeS002G034082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P00LogK : Int := 2
def q11EdgeS002G034082P00LogDown : Rat := ((158249227343 : Rat) / 137438953472)
def q11EdgeS002G034082P00LogUp : Rat := ((1265993818745 : Rat) / 1099511627776)
def q11EdgeS002G034082P00LogY : Rat := ((20810273871 : Rat) / 295688180815)
theorem q11EdgeS002G034082P00LogK_exact : logRed q11EdgeS002G034082P00LogArgument = q11EdgeS002G034082P00LogK := by
  have hBridge1 : q11EdgeS002G034082P00LogArgument = N3.frac (456771866652249927942256439944223696955921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5986176527595462994507754189664005162481 : Int) * 456771866652249927942256439944223696955921 + (-27570285899307959244421575355417610472188 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P00LogArgument.num = (456771866652249927942256439944223696955921 : Int) ∧ q11EdgeS002G034082P00LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (5986176527595462994507754189664005162481) (-27570285899307959244421575355417610472188) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 456771866652249927942256439944223696955921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (456771866652249927942256439944223696955921 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 456771866652249927942256439944223696955921 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396704921611030131150343492527192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456771866652249927942256439944223696955921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (456771866652249927942256439944223696955921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P00LogArgument / pow2z (2 : Int)) = N3.frac (456771866652249927942256439944223696955921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (396704921611030131150343492527192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396704921611030131150343492527192099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (456771866652249927942256439944223696955921 : Int) * 3 ≤ (4 : Int) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216504086487370740774604650276097309132237 rfl
  have hBridge42 : (q11EdgeS002G034082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (396704921611030131150343492527192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396704921611030131150343492527192099999999 rfl
  have hInt45 : (2 : Int) * 396704921611030131150343492527192100000000 ≤ (456771866652249927942256439944223696955921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576905756734689521526082334778286890867763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 456771866652249927942256439944223696955921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G034082P00LogDown_exact : rdn (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK) = q11EdgeS002G034082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogArgument = N3.frac (456771866652249927942256439944223696955921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396704921611030131150343492527192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456771866652249927942256439944223696955921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (456771866652249927942256439944223696955921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK) = N3.frac (456771866652249927942256439944223696955921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396704921611030131150343492527192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1265993818744 : Int) * 396704921611030131150343492527192100000000 ≤ (456771866652249927942256439944223696955921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210121677898576725682229750008512431261696 rfl
  have hInt18 : (456771866652249927942256439944223696955921 : Int) * 1099511627776 < ((1265993818744 : Int)+1) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186583243712453405468113742518679668738303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK)) = N3.frac (1265993818744) 1099511627776 := root129_rdn_cert (1265993818744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P00LogDown = N3.frac (158249227343) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265993818744 : Int) * 137438953472 = (158249227343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK)) = q11EdgeS002G034082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P00LogUp_exact : rup (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK) = q11EdgeS002G034082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogArgument = N3.frac (456771866652249927942256439944223696955921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396704921611030131150343492527192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456771866652249927942256439944223696955921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (456771866652249927942256439944223696955921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK) = N3.frac (456771866652249927942256439944223696955921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396704921611030131150343492527192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1265993818745 : Int)-1) * 396704921611030131150343492527192100000000 < (456771866652249927942256439944223696955921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210121677898576725682229750008512431261695 rfl
  have hInt18 : (456771866652249927942256439944223696955921 : Int) * 1099511627776 ≤ (1265993818745 : Int) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186583243712453405468113742518679668738304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK)) = N3.frac (1265993818745) 1099511627776 := root129_rup_cert (1265993818745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P00LogUp = N3.frac (1265993818745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265993818745 : Int) * 1099511627776 = (1265993818745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P00LogArgument / pow2z q11EdgeS002G034082P00LogK)) = q11EdgeS002G034082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P00LogY_exact : logCoordinate q11EdgeS002G034082P00LogDown = q11EdgeS002G034082P00LogY := by
  have hBridge1 : q11EdgeS002G034082P00LogDown = N3.frac (158249227343) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((158249227343 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (20810273871 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P00LogDown - (1 : Rat)) = N3.frac (20810273871) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((158249227343 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (295688180815 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P00LogDown + (1 : Rat)) = N3.frac (295688180815) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20810273871 : Int) * 137438953472 * (295688180815 : Int) = (20810273871 : Int) * 137438953472 * (295688180815 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P00LogDown - (1 : Rat)) / (q11EdgeS002G034082P00LogDown + (1 : Rat))) = N3.frac (20810273871) (295688180815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P00LogDown = ((q11EdgeS002G034082P00LogDown - (1 : Rat)) / (q11EdgeS002G034082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P00LogDown = N3.frac (20810273871) (295688180815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt23 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20810273871 : Int) * 295688180815 = (20810273871 : Int) * 295688180815 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P00LogDown = q11EdgeS002G034082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P00LogH0 : Rat := ((394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332 : Rat) / 393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125)
def q11EdgeS002G034082P00LogH1 : Rat := ((4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781 : Rat) / 13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375)
def q11EdgeS002G034082P00LogH2 : Rat := ((10329142380108964612277857475120060021675219383745443277888221396917472 : Rat) / 51462931003757337360154612122003524655491682673292290030652473167078125)
def q11EdgeS002G034082P00LogH3 : Rat := ((84412197814090991005914895859491174698145614967 : Rat) / 588608577488256618352719768838320592264713498125)
def q11EdgeS002G034082P00LogH4 : Rat := ((965644110497799702628244 : Rat) / 8655718527094729272358275)
def q11EdgeS002G034082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P00LogP1 : Rat := ((433067498586025324641 : Rat) / 87431500273684134064225)
def q11EdgeS002G034082P00LogP2 : Rat := ((187547458331557046557256917556589441778881 : Rat) / 7644267240107228809775581413484683016424850625)
def q11EdgeS002G034082P00LogP3 : Rat := ((81220708645814224751165905453152099469939964016959706562706721 : Rat) / 668349753295549835846163793792253566954437437315484286112369781390625)
def q11EdgeS002G034082P00LogP4 : Rat := ((35174049126627126637532447803078873117328197735657061121744250239480362397697612161 : Rat) / 58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625)
def q11EdgeS002G034082P00LogP5 : Rat := ((15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201 : Rat) / 5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625)
def q11EdgeS002G034082P00LogP6 : Rat := ((6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841 : Rat) / 446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625)
theorem q11EdgeS002G034082P00LogH6_exact : hsum (q11EdgeS002G034082P00LogY ^ 2) 6 0 = q11EdgeS002G034082P00LogH6 := by
  have hBridge1 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt2 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge6 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge8 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P00LogH5_exact : hsum (q11EdgeS002G034082P00LogY ^ 2) 5 1 = q11EdgeS002G034082P00LogH5 := by
  have hBridge1 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt2 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge6 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge8 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (433067498586025324641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 87431500273684134064225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH6)) = q11EdgeS002G034082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 5 0 q11EdgeS002G034082P00LogH6 q11EdgeS002G034082P00LogH5 q11EdgeS002G034082P00LogH6_exact hBridge32
theorem q11EdgeS002G034082P00LogH4_exact : hsum (q11EdgeS002G034082P00LogY ^ 2) 4 2 = q11EdgeS002G034082P00LogH4 := by
  have hBridge1 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt2 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge6 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge8 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogH4 = N3.frac (965644110497799702628244) (8655718527094729272358275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (961746503010525474706475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (433067498586025324641 : Int) * (1 : Int) * (961746503010525474706475 : Int) = (433067498586025324641 : Int) * 87431500273684134064225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH5) = N3.frac (433067498586025324641) (961746503010525474706475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (961746503010525474706475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8655718527094729272358275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 961746503010525474706475 + (433067498586025324641 : Int) * 9) * (8655718527094729272358275 : Int) = (965644110497799702628244 : Int) * 9 * 961746503010525474706475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH5)) = N3.frac (965644110497799702628244) (8655718527094729272358275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8655718527094729272358275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8655718527094729272358275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (965644110497799702628244 : Int) * 8655718527094729272358275 = (965644110497799702628244 : Int) * 8655718527094729272358275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH5)) = q11EdgeS002G034082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 4 1 q11EdgeS002G034082P00LogH5 q11EdgeS002G034082P00LogH4 q11EdgeS002G034082P00LogH5_exact hBridge32
theorem q11EdgeS002G034082P00LogH3_exact : hsum (q11EdgeS002G034082P00LogY ^ 2) 3 3 = q11EdgeS002G034082P00LogH3 := by
  have hBridge1 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt2 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge6 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge8 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogH3 = N3.frac (84412197814090991005914895859491174698145614967) (588608577488256618352719768838320592264713498125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P00LogH4 = N3.frac (965644110497799702628244) (8655718527094729272358275) := rfl
  have hInt19 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8655718527094729272358275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84086939641179516907531395548331513180673356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (433067498586025324641 : Int) * (965644110497799702628244 : Int) * (84086939641179516907531395548331513180673356875 : Int) = (46465453273067728340500044451380216781751156 : Int) * 87431500273684134064225 * 8655718527094729272358275 := rfl
  have hBridge23 : ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH4) = N3.frac (46465453273067728340500044451380216781751156) (84086939641179516907531395548331513180673356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84086939641179516907531395548331513180673356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (588608577488256618352719768838320592264713498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84086939641179516907531395548331513180673356875 + (46465453273067728340500044451380216781751156 : Int) * 7) * (588608577488256618352719768838320592264713498125 : Int) = (84412197814090991005914895859491174698145614967 : Int) * 7 * 84086939641179516907531395548331513180673356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH4)) = N3.frac (84412197814090991005914895859491174698145614967) (588608577488256618352719768838320592264713498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (588608577488256618352719768838320592264713498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (588608577488256618352719768838320592264713498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84412197814090991005914895859491174698145614967 : Int) * 588608577488256618352719768838320592264713498125 = (84412197814090991005914895859491174698145614967 : Int) * 588608577488256618352719768838320592264713498125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH4)) = q11EdgeS002G034082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 3 2 q11EdgeS002G034082P00LogH4 q11EdgeS002G034082P00LogH3 q11EdgeS002G034082P00LogH4_exact hBridge32
theorem q11EdgeS002G034082P00LogH2_exact : hsum (q11EdgeS002G034082P00LogY ^ 2) 2 4 = q11EdgeS002G034082P00LogH2 := by
  have hBridge1 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt2 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge6 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge8 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogH2 = N3.frac (10329142380108964612277857475120060021675219383745443277888221396917472) (51462931003757337360154612122003524655491682673292290030652473167078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P00LogH3 = N3.frac (84412197814090991005914895859491174698145614967) (588608577488256618352719768838320592264713498125) := rfl
  have hInt19 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (588608577488256618352719768838320592264713498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (433067498586025324641 : Int) * (84412197814090991005914895859491174698145614967 : Int) * (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) = (36556179357497140246935050719355090576882849086985271757726763501847 : Int) * 87431500273684134064225 * 588608577488256618352719768838320592264713498125 := rfl
  have hBridge23 : ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH3) = N3.frac (36556179357497140246935050719355090576882849086985271757726763501847) (51462931003757337360154612122003524655491682673292290030652473167078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51462931003757337360154612122003524655491682673292290030652473167078125 + (36556179357497140246935050719355090576882849086985271757726763501847 : Int) * 5) * (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) = (10329142380108964612277857475120060021675219383745443277888221396917472 : Int) * 5 * 51462931003757337360154612122003524655491682673292290030652473167078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH3)) = N3.frac (10329142380108964612277857475120060021675219383745443277888221396917472) (51462931003757337360154612122003524655491682673292290030652473167078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10329142380108964612277857475120060021675219383745443277888221396917472 : Int) * 51462931003757337360154612122003524655491682673292290030652473167078125 = (10329142380108964612277857475120060021675219383745443277888221396917472 : Int) * 51462931003757337360154612122003524655491682673292290030652473167078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH3)) = q11EdgeS002G034082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 2 3 q11EdgeS002G034082P00LogH3 q11EdgeS002G034082P00LogH2 q11EdgeS002G034082P00LogH3_exact hBridge32
theorem q11EdgeS002G034082P00LogH1_exact : hsum (q11EdgeS002G034082P00LogY ^ 2) 1 5 = q11EdgeS002G034082P00LogH1 := by
  have hBridge1 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt2 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge6 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge8 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogH1 = N3.frac (4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781) (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P00LogH2 = N3.frac (10329142380108964612277857475120060021675219383745443277888221396917472) (51462931003757337360154612122003524655491682673292290030652473167078125) := rfl
  have hInt19 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51462931003757337360154612122003524655491682673292290030652473167078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4499481266139597349574642335021027282588988007471520743456750353315543986846169040124342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (433067498586025324641 : Int) * (10329142380108964612277857475120060021675219383745443277888221396917472 : Int) * (4499481266139597349574642335021027282588988007471520743456750353315543986846169040124342578125 : Int) = (4473215853092693288576179225415353764549874781773366925280290119462010632563700045485027552 : Int) * 87431500273684134064225 * 51462931003757337360154612122003524655491682673292290030652473167078125 := rfl
  have hBridge23 : ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH2) = N3.frac (4473215853092693288576179225415353764549874781773366925280290119462010632563700045485027552) (4499481266139597349574642335021027282588988007471520743456750353315543986846169040124342578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4499481266139597349574642335021027282588988007471520743456750353315543986846169040124342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4499481266139597349574642335021027282588988007471520743456750353315543986846169040124342578125 + (4473215853092693288576179225415353764549874781773366925280290119462010632563700045485027552 : Int) * 3) * (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 : Int) = (4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781 : Int) * 3 * 4499481266139597349574642335021027282588988007471520743456750353315543986846169040124342578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH2)) = N3.frac (4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781) (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781 : Int) * 13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 = (4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781 : Int) * 13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH2)) = q11EdgeS002G034082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 1 4 q11EdgeS002G034082P00LogH2 q11EdgeS002G034082P00LogH1 q11EdgeS002G034082P00LogH2_exact hBridge32
theorem q11EdgeS002G034082P00LogH0_exact : hsum (q11EdgeS002G034082P00LogY ^ 2) 0 6 = q11EdgeS002G034082P00LogH0 := by
  have hBridge1 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt2 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge6 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge8 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P00LogH0 = N3.frac (394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332) (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P00LogH1 = N3.frac (4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781) (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375) := rfl
  have hInt19 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (433067498586025324641 : Int) * (4512900913698875429440370872697273343882637631816840844232591223673930018743860140260797660781 : Int) * (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) = (651463570020720043554821983895165436027069193171967602754947865895220008470219632589119521386838046500932972868207 : Int) * 87431500273684134064225 * 13498443798418792048723927005063081847766964022414562230370251059946631960538507120373027734375 := rfl
  have hBridge23 : ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH1) = N3.frac (651463570020720043554821983895165436027069193171967602754947865895220008470219632589119521386838046500932972868207) (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 + (651463570020720043554821983895165436027069193171967602754947865895220008470219632589119521386838046500932972868207 : Int) * 1) * (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) = (394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332 : Int) * 1 * 393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH1)) = N3.frac (394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332) (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332 : Int) * 393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 = (394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332 : Int) * 393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P00LogY ^ 2) * q11EdgeS002G034082P00LogH1)) = q11EdgeS002G034082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 0 5 q11EdgeS002G034082P00LogH1 q11EdgeS002G034082P00LogH0 q11EdgeS002G034082P00LogH1_exact hBridge32
theorem q11EdgeS002G034082P00LogP0_exact : (q11EdgeS002G034082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P00LogP0 := by
  have hBridge1 : q11EdgeS002G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P00LogP1_exact : (q11EdgeS002G034082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P00LogP1 := by
  have hBridge1 : q11EdgeS002G034082P00LogP1 = N3.frac (433067498586025324641) (87431500273684134064225) := rfl
  have hBridge2 : q11EdgeS002G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt4 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge8 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge10 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (433067498586025324641 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 1 * 87431500273684134064225 := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogP0 * (q11EdgeS002G034082P00LogY ^ 2)) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (433067498586025324641 : Int) * 87431500273684134064225 = (433067498586025324641 : Int) * 87431500273684134064225 := rfl
  have hBridge19 : (q11EdgeS002G034082P00LogP0 * (q11EdgeS002G034082P00LogY ^ 2)) = q11EdgeS002G034082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 0 q11EdgeS002G034082P00LogP0 q11EdgeS002G034082P00LogP1 q11EdgeS002G034082P00LogP0_exact hBridge19
theorem q11EdgeS002G034082P00LogP2_exact : (q11EdgeS002G034082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P00LogP2 := by
  have hBridge1 : q11EdgeS002G034082P00LogP2 = N3.frac (187547458331557046557256917556589441778881) (7644267240107228809775581413484683016424850625) := rfl
  have hBridge2 : q11EdgeS002G034082P00LogP1 = N3.frac (433067498586025324641) (87431500273684134064225) := rfl
  have hBridge3 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt4 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge8 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge10 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge9.trans hBridge8
  have hInt11 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7644267240107228809775581413484683016424850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (433067498586025324641 : Int) * (433067498586025324641 : Int) * (7644267240107228809775581413484683016424850625 : Int) = (187547458331557046557256917556589441778881 : Int) * 87431500273684134064225 * 87431500273684134064225 := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogP1 * (q11EdgeS002G034082P00LogY ^ 2)) = N3.frac (187547458331557046557256917556589441778881) (7644267240107228809775581413484683016424850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7644267240107228809775581413484683016424850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7644267240107228809775581413484683016424850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187547458331557046557256917556589441778881 : Int) * 7644267240107228809775581413484683016424850625 = (187547458331557046557256917556589441778881 : Int) * 7644267240107228809775581413484683016424850625 := rfl
  have hBridge19 : (q11EdgeS002G034082P00LogP1 * (q11EdgeS002G034082P00LogY ^ 2)) = q11EdgeS002G034082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 1 q11EdgeS002G034082P00LogP1 q11EdgeS002G034082P00LogP2 q11EdgeS002G034082P00LogP1_exact hBridge19
theorem q11EdgeS002G034082P00LogP3_exact : (q11EdgeS002G034082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P00LogP3 := by
  have hBridge1 : q11EdgeS002G034082P00LogP3 = N3.frac (81220708645814224751165905453152099469939964016959706562706721) (668349753295549835846163793792253566954437437315484286112369781390625) := rfl
  have hBridge2 : q11EdgeS002G034082P00LogP2 = N3.frac (187547458331557046557256917556589441778881) (7644267240107228809775581413484683016424850625) := rfl
  have hBridge3 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt4 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge8 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge10 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge9.trans hBridge8
  have hInt11 : (7644267240107228809775581413484683016424850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668349753295549835846163793792253566954437437315484286112369781390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187547458331557046557256917556589441778881 : Int) * (433067498586025324641 : Int) * (668349753295549835846163793792253566954437437315484286112369781390625 : Int) = (81220708645814224751165905453152099469939964016959706562706721 : Int) * 7644267240107228809775581413484683016424850625 * 87431500273684134064225 := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogP2 * (q11EdgeS002G034082P00LogY ^ 2)) = N3.frac (81220708645814224751165905453152099469939964016959706562706721) (668349753295549835846163793792253566954437437315484286112369781390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668349753295549835846163793792253566954437437315484286112369781390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668349753295549835846163793792253566954437437315484286112369781390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81220708645814224751165905453152099469939964016959706562706721 : Int) * 668349753295549835846163793792253566954437437315484286112369781390625 = (81220708645814224751165905453152099469939964016959706562706721 : Int) * 668349753295549835846163793792253566954437437315484286112369781390625 := rfl
  have hBridge19 : (q11EdgeS002G034082P00LogP2 * (q11EdgeS002G034082P00LogY ^ 2)) = q11EdgeS002G034082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 2 q11EdgeS002G034082P00LogP2 q11EdgeS002G034082P00LogP3 q11EdgeS002G034082P00LogP2_exact hBridge19
theorem q11EdgeS002G034082P00LogP4_exact : (q11EdgeS002G034082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P00LogP4 := by
  have hBridge1 : q11EdgeS002G034082P00LogP4 = N3.frac (35174049126627126637532447803078873117328197735657061121744250239480362397697612161) (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625) := rfl
  have hBridge2 : q11EdgeS002G034082P00LogP3 = N3.frac (81220708645814224751165905453152099469939964016959706562706721) (668349753295549835846163793792253566954437437315484286112369781390625) := rfl
  have hBridge3 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt4 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge8 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge10 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge9.trans hBridge8
  have hInt11 : (668349753295549835846163793792253566954437437315484286112369781390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81220708645814224751165905453152099469939964016959706562706721 : Int) * (433067498586025324641 : Int) * (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 : Int) = (35174049126627126637532447803078873117328197735657061121744250239480362397697612161 : Int) * 668349753295549835846163793792253566954437437315484286112369781390625 * 87431500273684134064225 := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogP3 * (q11EdgeS002G034082P00LogY ^ 2)) = N3.frac (35174049126627126637532447803078873117328197735657061121744250239480362397697612161) (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35174049126627126637532447803078873117328197735657061121744250239480362397697612161 : Int) * 58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 = (35174049126627126637532447803078873117328197735657061121744250239480362397697612161 : Int) * 58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 := rfl
  have hBridge19 : (q11EdgeS002G034082P00LogP3 * (q11EdgeS002G034082P00LogY ^ 2)) = q11EdgeS002G034082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 3 q11EdgeS002G034082P00LogP3 q11EdgeS002G034082P00LogP4 q11EdgeS002G034082P00LogP3_exact hBridge19
theorem q11EdgeS002G034082P00LogP5_exact : (q11EdgeS002G034082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P00LogP5 := by
  have hBridge1 : q11EdgeS002G034082P00LogP5 = N3.frac (15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201) (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625) := rfl
  have hBridge2 : q11EdgeS002G034082P00LogP4 = N3.frac (35174049126627126637532447803078873117328197735657061121744250239480362397697612161) (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625) := rfl
  have hBridge3 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt4 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge8 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge10 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge9.trans hBridge8
  have hInt11 : (58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35174049126627126637532447803078873117328197735657061121744250239480362397697612161 : Int) * (433067498586025324641 : Int) * (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 : Int) = (15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201 : Int) * 58434821638176588955514835519753601072584259837292477187750004588513558270729468053562890625 * 87431500273684134064225 := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogP4 * (q11EdgeS002G034082P00LogY ^ 2)) = N3.frac (15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201) (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201 : Int) * 5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 = (15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201 : Int) * 5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 := rfl
  have hBridge19 : (q11EdgeS002G034082P00LogP4 * (q11EdgeS002G034082P00LogY ^ 2)) = q11EdgeS002G034082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 4 q11EdgeS002G034082P00LogP4 q11EdgeS002G034082P00LogP5 q11EdgeS002G034082P00LogP4_exact hBridge19
theorem q11EdgeS002G034082P00LogP6_exact : (q11EdgeS002G034082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P00LogP6 := by
  have hBridge1 : q11EdgeS002G034082P00LogP6 = N3.frac (6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841) (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625) := rfl
  have hBridge2 : q11EdgeS002G034082P00LogP5 = N3.frac (15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201) (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625) := rfl
  have hBridge3 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hInt4 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge8 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge10 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge9.trans hBridge8
  have hInt11 : (5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15232737470410378470215474469011935736551466896140973606608726192411815234470807228393715495600534559201 : Int) * (433067498586025324641 : Int) * (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 : Int) = (6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841 : Int) * 5109044124050919996505892848821270681221795228152106543727861138074847931633887073405499164137312920979920400390625 * 87431500273684134064225 := rfl
  have hBridge15 : (q11EdgeS002G034082P00LogP5 * (q11EdgeS002G034082P00LogY ^ 2)) = N3.frac (6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841) (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841 : Int) * 446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 = (6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841 : Int) * 446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 := rfl
  have hBridge19 : (q11EdgeS002G034082P00LogP5 * (q11EdgeS002G034082P00LogY ^ 2)) = q11EdgeS002G034082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00LogY ^ 2) 5 q11EdgeS002G034082P00LogP5 q11EdgeS002G034082P00LogP6 q11EdgeS002G034082P00LogP5_exact hBridge19
def q11EdgeS002G034082P00LogPositive : QI := ⟨((1679268381525 : Rat) / 1099511627776), ((1679268381527 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P00LogPositive_exact : logPos q11EdgeS002G034082P00LogArgument q11EdgeS002G034082P00LogK = q11EdgeS002G034082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P00LogArgument q11EdgeS002G034082P00LogK q11EdgeS002G034082P00LogDown q11EdgeS002G034082P00LogUp q11EdgeS002G034082P00LogY q11EdgeS002G034082P00LogH0 q11EdgeS002G034082P00LogP6 q11EdgeS002G034082P00LogPositive
    q11EdgeS002G034082P00LogDown_exact q11EdgeS002G034082P00LogUp_exact q11EdgeS002G034082P00LogY_exact q11EdgeS002G034082P00LogH0_exact q11EdgeS002G034082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P00LogDown = N3.frac (158249227343) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G034082P00LogUp = N3.frac (1265993818745) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P00LogY = N3.frac (20810273871) (295688180815) := rfl
  have hBridge7 : q11EdgeS002G034082P00LogH0 = N3.frac (394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332) (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125) := rfl
  have hBridge8 : q11EdgeS002G034082P00LogP6 = N3.frac (6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841) (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (158249227343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158249227342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (295688180815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295688180814 rfl
  have hInt15 : (0 : Int) * 295688180815 ≤ (20810273871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20810273871 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G034082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20810273871 : Int) * (394047861121941559774508571343133007890105301760884171469800255497658510744279524284812555159959932961954803802946332 : Int) * (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 : Int) = (8200243908229377186164440374087540209373095200673098163395467922572047007822452946944544678778060418325079690663385485634891172 : Int) * 295688180815 * 393396397551920839730953749359237842454078232567712203867045307631763290735809304652223435638573094915453870830078125 := rfl
  have hBridge21 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0) = N3.frac (8200243908229377186164440374087540209373095200673098163395467922572047007822452946944544678778060418325079690663385485634891172) (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8200243908229377186164440374087540209373095200673098163395467922572047007822452946944544678778060418325079690663385485634891172 : Int) * (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 : Int) = (16400487816458754372328880748175080418746190401346196326790935845144094015644905893889089357556120836650159381326770971269782344 : Int) * 1 * 116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) = N3.frac (16400487816458754372328880748175080418746190401346196326790935845144094015644905893889089357556120836650159381326770971269782344) (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (132081365302118156432352222360373988042149091520892681494117008776113165360986126527141967088237098265907940938132511772867470828181753629398193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20810273871 : Int) * (6596803512928241558597650223681577916489697651458000132713856005029542799202169693985645268460310065289205421406905858571841 : Int) * (132081365302118156432352222360373988042149091520892681494117008776113165360986126527141967088237098265907940938132511772867470828181753629398193359375 : Int) = (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511 : Int) * 295688180815 * 446691392730222328661297940625885574567276744875504101721553989317552916951839262602221597317236341514768438168871798207276852558837890625 := rfl
  have hBridge31 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) = N3.frac (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511) (132081365302118156432352222360373988042149091520892681494117008776113165360986126527141967088237098265907940938132511772867470828181753629398193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (295688180815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (20810273871 : Int) * (20810273871 : Int) * (87431500273684134064225 : Int) = (433067498586025324641 : Int) * 295688180815 * 295688180815 := rfl
  have hBridge36 : (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) = N3.frac (433067498586025324641) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G034082P00LogY ^ 2) = (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogY) := pow_two q11EdgeS002G034082P00LogY
  have hBridge38 : (q11EdgeS002G034082P00LogY ^ 2) = N3.frac (433067498586025324641) (87431500273684134064225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 87431500273684134064225 - (433067498586025324641 : Int) * 1) * (87431500273684134064225 : Int) = (86998432775098108739584 : Int) * 1 * 87431500273684134064225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2)) = N3.frac (86998432775098108739584) (87431500273684134064225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (132081365302118156432352222360373988042149091520892681494117008776113165360986126527141967088237098265907940938132511772867470828181753629398193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87431500273684134064225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (131427137177218509380167253016876730460024613702032026908733127634575113341286691757396798867180903471278914706358147468179562793658849689600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86998432775098108739584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511 : Int) * 87431500273684134064225 * (131427137177218509380167253016876730460024613702032026908733127634575113341286691757396798867180903471278914706358147468179562793658849689600000000000 : Int) = (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511 : Int) * 132081365302118156432352222360373988042149091520892681494117008776113165360986126527141967088237098265907940938132511772867470828181753629398193359375 * (86998432775098108739584 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))) = N3.frac (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511) (131427137177218509380167253016876730460024613702032026908733127634575113341286691757396798867180903471278914706358147468179562793658849689600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (131427137177218509380167253016876730460024613702032026908733127634575113341286691757396798867180903471278914706358147468179562793658849689600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511 : Int) * (65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 : Int) = (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511 : Int) * 1 * 131427137177218509380167253016876730460024613702032026908733127634575113341286691757396798867180903471278914706358147468179562793658849689600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2)))) = N3.frac (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511) (65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G034082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G034082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G034082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G034082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1265993818745 : Int) * 137438953472 - (158249227343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G034082P00LogUp - q11EdgeS002G034082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1265993818744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (158249227343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1265993818744 : Int) = (1 : Int) * 1099511627776 * (158249227343 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G034082P00LogUp - q11EdgeS002G034082P00LogDown) / q11EdgeS002G034082P00LogDown) = N3.frac (1) (1265993818744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5059944781322912611136439241149754122710947627528233035986225413931141863639537632659776756386464783644238216194788677524913167555865713049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16400487816458754372328880748175080418746190401346196326790935845144094015644905893889089357556120836650159381326770971269782344 : Int) * 65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 - (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511 : Int) * 116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875) * (5059944781322912611136439241149754122710947627528233035986225413931141863639537632659776756386464783644238216194788677524913167555865713049600000000000 : Int) = (713408368389490685345604639048554262342036503123886031786594543371418560161677551824813378227141481320374906019047087709060911097364256441779251231101 : Int) * 116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 * 65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) = N3.frac (713408368389490685345604639048554262342036503123886031786594543371418560161677551824813378227141481320374906019047087709060911097364256441779251231101) (5059944781322912611136439241149754122710947627528233035986225413931141863639537632659776756386464783644238216194788677524913167555865713049600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G034082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5059944781322912611136439241149754122710947627528233035986225413931141863639537632659776756386464783644238216194788677524913167555865713049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((713408368389490685345604639048554262342036503123886031786594543371418560161677551824813378227141481320374906019047087709060911097364256441779251231101 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5059944781322912611136439241149754122710947627528233035986225413931141863639537632659776756386464783644238216194788677524913167555865713049600000000000) * (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 : Int) = (75468567249174438177329189050840117771693463003626583424210282235058618402267792102776753295056448753075487303156612796744150073525657754160856602937697395861 : Int) * 5059944781322912611136439241149754122710947627528233035986225413931141863639537632659776756386464783644238216194788677524913167555865713049600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) + ((q11EdgeS002G034082P00LogK : Rat) * L2.lo)) = N3.frac (75468567249174438177329189050840117771693463003626583424210282235058618402267792102776753295056448753075487303156612796744150073525657754160856602937697395861) (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16400487816458754372328880748175080418746190401346196326790935845144094015644905893889089357556120836650159381326770971269782344 : Int) * 65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 + (137281287777211596004860995851878046339576175076826485215729689941122739097313111629257539579314370952246255639455677047594404138666511 : Int) * 116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875) * (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 : Int) = (142681673677902365332784465926867802187079538468604465303511274930028356506785696945326872889266477396294024086434746726485877454325917196003321174759 : Int) * 116322665131301992608932888192936509550151967765637307867921035142818123348369396069366063928878916277954881295795794765576171875 * 65713568588609254690083626508438365230012306851016013454366563817287556670643345878698399433590451735639457353179073734089781396829424844800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) = N3.frac (142681673677902365332784465926867802187079538468604465303511274930028356506785696945326872889266477396294024086434746726485877454325917196003321174759) (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1265993818744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((142681673677902365332784465926867802187079538468604465303511274930028356506785696945326872889266477396294024086434746726485877454325917196003321174759 : Int) * 1265993818744 + (1 : Int) * 1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000) * (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 : Int) = (142681673678701728600820468493515802942675517423360136300924808417852683440303889791818617802938794503536872431007127943972285519625881427683321174759 : Int) * 1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 * 1265993818744 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) + ((q11EdgeS002G034082P00LogUp - q11EdgeS002G034082P00LogDown) / q11EdgeS002G034082P00LogDown)) = N3.frac (142681673678701728600820468493515802942675517423360136300924808417852683440303889791818617802938794503536872431007127943972285519625881427683321174759) (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G034082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((142681673678701728600820468493515802942675517423360136300924808417852683440303889791818617802938794503536872431007127943972285519625881427683321174759 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000) * (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 : Int) = (75468567249213676045186782732301744506006099355923596685572112254325232885781604094594546210240350769312098725507799140280175395138496895290614229674081491819 : Int) * 1011988956264582522227287848229950824542189525505646607197245082786228372727907526531955351277292956728847643238957735504982633511173142609920000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) + ((q11EdgeS002G034082P00LogUp - q11EdgeS002G034082P00LogDown) / q11EdgeS002G034082P00LogDown)) + ((q11EdgeS002G034082P00LogK : Rat) * L2.hi)) = N3.frac (75468567249213676045186782732301744506006099355923596685572112254325232885781604094594546210240350769312098725507799140280175395138496895290614229674081491819) (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1679268381525 : Int) * 49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 ≤ (75468567249174438177329189050840117771693463003626583424210282235058618402267792102776753295056448753075487303156612796744150073525657754160856602937697395861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11552189653424730234844293934189624091148672413186321746108759908031761696535136767847302547325617802680662110461521092945611154242926838545367236444355035136 rfl
  have hInt114 : (75468567249174438177329189050840117771693463003626583424210282235058618402267792102776753295056448753075487303156612796744150073525657754160856602937697395861 : Int) * 1099511627776 < ((1679268381525 : Int)+1) * 49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37861333601681838233284995530163443513450425511894078995944222649889545565569722926095829839260952350095101719565712086008618997669824265454632763555644964863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) + ((q11EdgeS002G034082P00LogK : Rat) * L2.lo))) = N3.frac (1679268381525) 1099511627776 := root129_rdn_cert (1679268381525 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1679268381527 : Int)-1) * 49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 < (75468567249213676045186782732301744506006099355923596685572112254325232885781604094594546210240350769312098725507799140280175395138496895290614229674081491819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5281158356880580233000649994842424686589622111110172002112509851039393736840558447436582424344054205652423986431024977678058726755775539817663027583117164543 rfl
  have hInt118 : (75468567249213676045186782732301744506006099355923596685572112254325232885781604094594546210240350769312098725507799140280175395138496895290614229674081491819 : Int) * 1099511627776 ≤ (1679268381527 : Int) * 49413523255106568468129289464353067604599097925080400742052982557921307262104859693943132386586570152775763830027233178954230151912751104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44132364898225988235128639469510642918009475813970228739940472706881913525264301246506549962242515947123339843596208201276171425156975564182336972416882835456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) + ((q11EdgeS002G034082P00LogUp - q11EdgeS002G034082P00LogDown) / q11EdgeS002G034082P00LogDown)) + ((q11EdgeS002G034082P00LogK : Rat) * L2.hi))) = N3.frac (1679268381527) 1099511627776 := root129_rup_cert (1679268381527 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G034082P00LogPositive.lo = N3.frac (1679268381525) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G034082P00LogPositive.hi = N3.frac (1679268381527) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1679268381525 : Int) * 1099511627776 = (1679268381525 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) + ((q11EdgeS002G034082P00LogK : Rat) * L2.lo))) = q11EdgeS002G034082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1679268381527 : Int) * 1099511627776 = (1679268381527 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P00LogY * q11EdgeS002G034082P00LogP6) / ((1 : Rat) - (q11EdgeS002G034082P00LogY ^ 2))))) + ((q11EdgeS002G034082P00LogUp - q11EdgeS002G034082P00LogDown) / q11EdgeS002G034082P00LogDown)) + ((q11EdgeS002G034082P00LogK : Rat) * L2.hi))) = q11EdgeS002G034082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G034082P00LogValue : QI := ⟨((1679268381525 : Rat) / 1099511627776), ((1679268381527 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P00LogValue_exact : logI q11EdgeS002G034082P00LogArgument = q11EdgeS002G034082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P00LogArgument q11EdgeS002G034082P00LogK q11EdgeS002G034082P00LogPositive q11EdgeS002G034082P00LogValue q11EdgeS002G034082P00LogK_exact q11EdgeS002G034082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P00LogArgument = N3.frac (456771866652249927942256439944223696955921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (456771866652249927942256439944223696955921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456771866652249927942256439944223696955920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P00LogPositive.lo = N3.frac (1679268381525) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082P00LogPositive.hi = N3.frac (1679268381527) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G034082P00LogValue.lo = N3.frac (1679268381525) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082P00LogValue.hi = N3.frac (1679268381527) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1679268381525 : Int) * 1099511627776 = (1679268381525 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082P00LogPositive.lo = q11EdgeS002G034082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1679268381527 : Int) * 1099511627776 = (1679268381527 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G034082P00LogPositive.hi = q11EdgeS002G034082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P00AtanMagnitude : Rat := ((224301828037912844637 : Rat) / 21002846637500000000)
def q11EdgeS002G034082P00AtanReduced : Rat := ((21002846637500000000 : Rat) / 224301828037912844637)
def q11EdgeS002G034082P00AtanRatio : Rat := ((21002846637500000000 : Rat) / 224301828037912844637)
def q11EdgeS002G034082P00AtanDown : Rat := ((102954462281 : Rat) / 1099511627776)
def q11EdgeS002G034082P00AtanUp : Rat := ((51477231141 : Rat) / 549755813888)
def q11EdgeS002G034082P00AtanIndex : Nat := 0
theorem q11EdgeS002G034082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P00AtanArgument = q11EdgeS002G034082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P00AtanArgument = N3.frac (224301828037912844637) (21002846637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt5 : (0 : Int) * 21002846637500000000 ≤ (224301828037912844637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224301828037912844637 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P00AtanMagnitude = N3.frac (224301828037912844637) (21002846637500000000) := rfl
  have hInt8 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224301828037912844637 : Int) * 21002846637500000000 = (224301828037912844637 : Int) * 21002846637500000000 := rfl
  have hBridge11 : q11EdgeS002G034082P00AtanArgument = q11EdgeS002G034082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P00AtanMagnitude = q11EdgeS002G034082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P00AtanMagnitude = N3.frac (224301828037912844637) (21002846637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt5 : (1 : Int) * 21002846637500000000 < (224301828037912844637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203298981400412844636 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21002846637500000000 * (224301828037912844637 : Int) = (21002846637500000000 : Int) * 1 * (224301828037912844637 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P00AtanMagnitude) = N3.frac (21002846637500000000) (224301828037912844637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P00AtanReduced = N3.frac (21002846637500000000) (224301828037912844637) := rfl
  have hInt14 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21002846637500000000 : Int) * 224301828037912844637 = (21002846637500000000 : Int) * 224301828037912844637 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P00AtanMagnitude) = q11EdgeS002G034082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P00AtanIndex_exact : atIdx q11EdgeS002G034082P00AtanReduced = q11EdgeS002G034082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P00AtanReduced = N3.frac (21002846637500000000) (224301828037912844637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (224301828037912844637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224301828037912844636 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21002846637500000000 : Int) * 8 < (1 : Int) * 224301828037912844637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56279054937912844636 rfl
  have hBridge13 : q11EdgeS002G034082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082P00AtanIndex]
theorem q11EdgeS002G034082P00AtanRatio_exact : (q11EdgeS002G034082P00AtanReduced - (q11EdgeS002G034082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P00AtanReduced * ((q11EdgeS002G034082P00AtanIndex : Rat) / 4)) = q11EdgeS002G034082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P00AtanReduced = N3.frac (21002846637500000000) (224301828037912844637) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21002846637500000000 : Int) * 1 - (0 : Int) * 224301828037912844637) * (224301828037912844637 : Int) = (21002846637500000000 : Int) * 224301828037912844637 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082P00AtanReduced - ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21002846637500000000) (224301828037912844637) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21002846637500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224301828037912844637 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082P00AtanReduced * ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P00AtanReduced * ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21002846637500000000 : Int) * 1 * (224301828037912844637 : Int) = (21002846637500000000 : Int) * 224301828037912844637 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P00AtanReduced - ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P00AtanReduced * ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21002846637500000000) (224301828037912844637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P00AtanRatio = N3.frac (21002846637500000000) (224301828037912844637) := rfl
  have hInt35 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (224301828037912844637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21002846637500000000 : Int) * 224301828037912844637 = (21002846637500000000 : Int) * 224301828037912844637 := rfl
  have hBridge38 : ((q11EdgeS002G034082P00AtanReduced - ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P00AtanReduced * ((q11EdgeS002G034082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P00AtanDown_exact : rdn q11EdgeS002G034082P00AtanRatio = q11EdgeS002G034082P00AtanDown := by
  have hBridge1 : q11EdgeS002G034082P00AtanRatio = N3.frac (21002846637500000000) (224301828037912844637) := rfl
  have hInt2 : 0 < (224301828037912844637 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102954462281 : Int) * 224301828037912844637 ≤ (21002846637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38667002054570363003 rfl
  have hInt4 : (21002846637500000000 : Int) * 1099511627776 < ((102954462281 : Int)+1) * 224301828037912844637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185634825983342481633 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P00AtanRatio) = N3.frac (102954462281) 1099511627776 := root129_rdn_cert (102954462281 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102954462281 : Int) * 1099511627776 = (102954462281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P00AtanRatio) = q11EdgeS002G034082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P00AtanUp_exact : rup q11EdgeS002G034082P00AtanRatio = q11EdgeS002G034082P00AtanUp := by
  have hBridge1 : q11EdgeS002G034082P00AtanRatio = N3.frac (21002846637500000000) (224301828037912844637) := rfl
  have hInt2 : 0 < (224301828037912844637 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102954462282 : Int)-1) * 224301828037912844637 < (21002846637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38667002054570363002 rfl
  have hInt4 : (21002846637500000000 : Int) * 1099511627776 ≤ (102954462282 : Int) * 224301828037912844637 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185634825983342481634 rfl
  have hBridge5 : (rup q11EdgeS002G034082P00AtanRatio) = N3.frac (102954462282) 1099511627776 := root129_rup_cert (102954462282 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P00AtanUp = N3.frac (51477231141) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102954462282 : Int) * 549755813888 = (51477231141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P00AtanRatio) = q11EdgeS002G034082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P00AtanH0 : Rat := ((811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G034082P00AtanH1 : Rat := ((223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G034082P00AtanH2 : Rat := ((110618973485249693624166475234482334766624339778465269595836808048421707263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G034082P00AtanH3 : Rat := ((13064459115257791901876427638005556655970658961725 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G034082P00AtanH4 : Rat := ((1200253402184435659660117 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G034082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P00AtanP1 : Rat := ((10599621303569851722961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G034082P00AtanP2 : Rat := ((112351971779091842733822070662527620294607521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G034082P00AtanP3 : Rat := ((1190888353567740670931327313863828043376467070819753149259118989681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G034082P00AtanP4 : Rat := ((12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G034082P00AtanP5 : Rat := ((133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G034082P00AtanP6 : Rat := ((1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G034082P00AtanH6_exact : hsum (-q11EdgeS002G034082P00AtanDown ^ 2) 6 0 = q11EdgeS002G034082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge8 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (-10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P00AtanH5_exact : hsum (-q11EdgeS002G034082P00AtanDown ^ 2) 5 1 = q11EdgeS002G034082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge8 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (-10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10599621303569851722961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH6)) = q11EdgeS002G034082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P00AtanDown ^ 2) 5 0 q11EdgeS002G034082P00AtanH6 q11EdgeS002G034082P00AtanH5 q11EdgeS002G034082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f6f5614dcac4504b : q11EdgeS002G034082P00AtanH4 = N3.frac (1200253402184435659660117) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanH4_exact : hsum (-q11EdgeS002G034082P00AtanDown ^ 2) 4 2 = q11EdgeS002G034082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge8 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (-10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P00AtanH4 = N3.frac (1200253402184435659660117) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6f5614dcac4504b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10599621303569851722961 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-963601936688168338451 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH5) = N3.frac (-963601936688168338451) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-963601936688168338451 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200253402184435659660117 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH5)) = N3.frac (1200253402184435659660117) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200253402184435659660117 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200253402184435659660117 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH5)) = q11EdgeS002G034082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P00AtanDown ^ 2) 4 1 q11EdgeS002G034082P00AtanH5 q11EdgeS002G034082P00AtanH4 q11EdgeS002G034082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e2afb16eead0b3f : q11EdgeS002G034082P00AtanH3 = N3.frac (13064459115257791901876427638005556655970658961725) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanH3_exact : hsum (-q11EdgeS002G034082P00AtanDown ^ 2) 3 3 = q11EdgeS002G034082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge8 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (-10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P00AtanH3 = N3.frac (13064459115257791901876427638005556655970658961725) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e2afb16eead0b3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P00AtanH4 = N3.frac (1200253402184435659660117) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6f5614dcac4504b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10599621303569851722961 : Int) * (1200253402184435659660117 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-12722231531476337422390836634427217276104846437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH4) = N3.frac (-12722231531476337422390836634427217276104846437) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-12722231531476337422390836634427217276104846437 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13064459115257791901876427638005556655970658961725 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH4)) = N3.frac (13064459115257791901876427638005556655970658961725) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13064459115257791901876427638005556655970658961725 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13064459115257791901876427638005556655970658961725 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH4)) = q11EdgeS002G034082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P00AtanDown ^ 2) 3 2 q11EdgeS002G034082P00AtanH4 q11EdgeS002G034082P00AtanH3 q11EdgeS002G034082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09c0a4cf5ebff963 : q11EdgeS002G034082P00AtanH2 = N3.frac (110618973485249693624166475234482334766624339778465269595836808048421707263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanH2_exact : hsum (-q11EdgeS002G034082P00AtanDown ^ 2) 2 4 = q11EdgeS002G034082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge8 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (-10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P00AtanH2 = N3.frac (110618973485249693624166475234482334766624339778465269595836808048421707263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09c0a4cf5ebff963
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P00AtanH3 = N3.frac (13064459115257791901876427638005556655970658961725) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e2afb16eead0b3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-10599621303569851722961 : Int) * (13064459115257791901876427638005556655970658961725 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-138478319157703827916253462464306346101429144939744953164876526602667725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH3) = N3.frac (-138478319157703827916253462464306346101429144939744953164876526602667725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-138478319157703827916253462464306346101429144939744953164876526602667725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110618973485249693624166475234482334766624339778465269595836808048421707263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH3)) = N3.frac (110618973485249693624166475234482334766624339778465269595836808048421707263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110618973485249693624166475234482334766624339778465269595836808048421707263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110618973485249693624166475234482334766624339778465269595836808048421707263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH3)) = q11EdgeS002G034082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P00AtanDown ^ 2) 2 3 q11EdgeS002G034082P00AtanH3 q11EdgeS002G034082P00AtanH2 q11EdgeS002G034082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf801c4609adc791 : q11EdgeS002G034082P00AtanH1 = N3.frac (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanH1_exact : hsum (-q11EdgeS002G034082P00AtanDown ^ 2) 1 5 = q11EdgeS002G034082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge8 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (-10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P00AtanH1 = N3.frac (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf801c4609adc791
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P00AtanH2 = N3.frac (110618973485249693624166475234482334766624339778465269595836808048421707263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09c0a4cf5ebff963
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10599621303569851722961 : Int) * (110618973485249693624166475234482334766624339778465269595836808048421707263 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1172519227933281221445684959544869518069352980259809644114267553625059557011500365489533717565743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH2) = N3.frac (-1172519227933281221445684959544869518069352980259809644114267553625059557011500365489533717565743) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1172519227933281221445684959544869518069352980259809644114267553625059557011500365489533717565743 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH2)) = N3.frac (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH2)) = q11EdgeS002G034082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P00AtanDown ^ 2) 1 4 q11EdgeS002G034082P00AtanH2 q11EdgeS002G034082P00AtanH1 q11EdgeS002G034082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28872959095ad59d : q11EdgeS002G034082P00AtanH0 = N3.frac (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanH0_exact : hsum (-q11EdgeS002G034082P00AtanDown ^ 2) 0 6 = q11EdgeS002G034082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge8 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (-10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P00AtanH0 = N3.frac (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28872959095ad59d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P00AtanH1 = N3.frac (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf801c4609adc791
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10599621303569851722961 : Int) * (223106119543762277430031594188258102515214621867188731200325101267708011649955757386921485410774737 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2364840377672864683240314746754612362955471221474206931940224309310698902869383440756103339114810519628381719713301636257 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH1) = N3.frac (-2364840377672864683240314746754612362955471221474206931940224309310698902869383440756103339114810519628381719713301636257) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2364840377672864683240314746754612362955471221474206931940224309310698902869383440756103339114810519628381719713301636257 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH1)) = N3.frac (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P00AtanDown ^ 2)) * q11EdgeS002G034082P00AtanH1)) = q11EdgeS002G034082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P00AtanDown ^ 2) 0 5 q11EdgeS002G034082P00AtanH1 q11EdgeS002G034082P00AtanH0 q11EdgeS002G034082P00AtanH1_exact hBridge33
theorem q11EdgeS002G034082P00AtanP0_exact : (q11EdgeS002G034082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c47a79fe5b009b89 : q11EdgeS002G034082P00AtanP1 = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanP1_exact : (q11EdgeS002G034082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P00AtanP1 = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c47a79fe5b009b89
  have hBridge2 : q11EdgeS002G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge10 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10599621303569851722961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00AtanP0 * (q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10599621303569851722961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10599621303569851722961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P00AtanP0 * (q11EdgeS002G034082P00AtanDown ^ 2)) = q11EdgeS002G034082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00AtanDown ^ 2) 0 q11EdgeS002G034082P00AtanP0 q11EdgeS002G034082P00AtanP1 q11EdgeS002G034082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab0cea99c3a3e5c4 : q11EdgeS002G034082P00AtanP2 = N3.frac (112351971779091842733822070662527620294607521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanP2_exact : (q11EdgeS002G034082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P00AtanP2 = N3.frac (112351971779091842733822070662527620294607521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab0cea99c3a3e5c4
  have hBridge2 : q11EdgeS002G034082P00AtanP1 = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c47a79fe5b009b89
  have hBridge3 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge10 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10599621303569851722961 : Int) * (10599621303569851722961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (112351971779091842733822070662527620294607521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00AtanP1 * (q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (112351971779091842733822070662527620294607521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112351971779091842733822070662527620294607521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (112351971779091842733822070662527620294607521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P00AtanP1 * (q11EdgeS002G034082P00AtanDown ^ 2)) = q11EdgeS002G034082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00AtanDown ^ 2) 1 q11EdgeS002G034082P00AtanP1 q11EdgeS002G034082P00AtanP2 q11EdgeS002G034082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_673bd376224b83e1 : q11EdgeS002G034082P00AtanP3 = N3.frac (1190888353567740670931327313863828043376467070819753149259118989681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanP3_exact : (q11EdgeS002G034082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P00AtanP3 = N3.frac (1190888353567740670931327313863828043376467070819753149259118989681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_673bd376224b83e1
  have hBridge2 : q11EdgeS002G034082P00AtanP2 = N3.frac (112351971779091842733822070662527620294607521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab0cea99c3a3e5c4
  have hBridge3 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge10 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112351971779091842733822070662527620294607521 : Int) * (10599621303569851722961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1190888353567740670931327313863828043376467070819753149259118989681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00AtanP2 * (q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (1190888353567740670931327313863828043376467070819753149259118989681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1190888353567740670931327313863828043376467070819753149259118989681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1190888353567740670931327313863828043376467070819753149259118989681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P00AtanP2 * (q11EdgeS002G034082P00AtanDown ^ 2)) = q11EdgeS002G034082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00AtanDown ^ 2) 2 q11EdgeS002G034082P00AtanP2 q11EdgeS002G034082P00AtanP3 q11EdgeS002G034082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4014724c3d7a760 : q11EdgeS002G034082P00AtanP4 = N3.frac (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanP4_exact : (q11EdgeS002G034082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P00AtanP4 = N3.frac (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4014724c3d7a760
  have hBridge2 : q11EdgeS002G034082P00AtanP3 = N3.frac (1190888353567740670931327313863828043376467070819753149259118989681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_673bd376224b83e1
  have hBridge3 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge10 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1190888353567740670931327313863828043376467070819753149259118989681 : Int) * (10599621303569851722961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00AtanP3 * (q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P00AtanP3 * (q11EdgeS002G034082P00AtanDown ^ 2)) = q11EdgeS002G034082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00AtanDown ^ 2) 3 q11EdgeS002G034082P00AtanP3 q11EdgeS002G034082P00AtanP4 q11EdgeS002G034082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c61abac0684ea25f : q11EdgeS002G034082P00AtanP5 = N3.frac (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanP5_exact : (q11EdgeS002G034082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P00AtanP5 = N3.frac (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c61abac0684ea25f
  have hBridge2 : q11EdgeS002G034082P00AtanP4 = N3.frac (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4014724c3d7a760
  have hBridge3 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge10 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12622965562649849849317975418855049968017950845392174358356013448812579531253631429765441 : Int) * (10599621303569851722961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00AtanP4 * (q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P00AtanP4 * (q11EdgeS002G034082P00AtanDown ^ 2)) = q11EdgeS002G034082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00AtanDown ^ 2) 4 q11EdgeS002G034082P00AtanP4 q11EdgeS002G034082P00AtanP5 q11EdgeS002G034082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_85778bdba5612839 : q11EdgeS002G034082P00AtanP6 = N3.frac (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanP6_exact : (q11EdgeS002G034082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P00AtanP6 = N3.frac (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_85778bdba5612839
  have hBridge2 : q11EdgeS002G034082P00AtanP5 = N3.frac (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c61abac0684ea25f
  have hBridge3 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102954462281 : Int) * (102954462281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10599621303569851722961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P00AtanDown ^ 2) = (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanDown) := pow_two q11EdgeS002G034082P00AtanDown
  have hBridge10 : (q11EdgeS002G034082P00AtanDown ^ 2) = N3.frac (10599621303569851722961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133798654692091948267335537995908130033315336337416527953744093296043616965098882224507840335329521413943990801 : Int) * (10599621303569851722961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P00AtanP5 * (q11EdgeS002G034082P00AtanDown ^ 2)) = N3.frac (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P00AtanP5 * (q11EdgeS002G034082P00AtanDown ^ 2)) = q11EdgeS002G034082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P00AtanDown ^ 2) 5 q11EdgeS002G034082P00AtanP5 q11EdgeS002G034082P00AtanP6 q11EdgeS002G034082P00AtanP5_exact hBridge19
def q11EdgeS002G034082P00AtanSeries : QI := ⟨((1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Rat) / (4095 * 2 ^ 520)), ((1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G034082P00AtanShifted : QI := ⟨((1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Rat) / (4095 * 2 ^ 520)), ((1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G034082P00AtanPositive : QI := ⟨((396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937 : Rat) / (78105926513671875 * 2 ^ 520)), ((396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G034082P00AtanValue : QI := ⟨((1624453685585 : Rat) / 1099511627776), ((1624453685587 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ae6433d4067c142e : q11EdgeS002G034082P00AtanSeries.lo = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_965210314ecad891 : q11EdgeS002G034082P00AtanSeries.hi = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanSeries_exact : atser q11EdgeS002G034082P00AtanRatio = q11EdgeS002G034082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P00AtanRatio q11EdgeS002G034082P00AtanDown q11EdgeS002G034082P00AtanUp q11EdgeS002G034082P00AtanH0 q11EdgeS002G034082P00AtanP6 q11EdgeS002G034082P00AtanSeries
    q11EdgeS002G034082P00AtanDown_exact q11EdgeS002G034082P00AtanUp_exact q11EdgeS002G034082P00AtanH0_exact q11EdgeS002G034082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P00AtanDown = N3.frac (102954462281) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P00AtanUp = N3.frac (51477231141) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G034082P00AtanH0 = N3.frac (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28872959095ad59d
  have hBridge7 : q11EdgeS002G034082P00AtanP6 = N3.frac (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_85778bdba5612839
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102954462281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102954462281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (102954462281 : Int) * (811043871219703341058374224434194128050901853519731199609717473000993302032435592867582182944128606382681117451702158777183 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (83500585647725169091004067708692867923048258926230152879477539495147400789632030884447362481588930136238838958332200745071760256934423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanH0) = N3.frac (83500585647725169091004067708692867923048258926230152879477539495147400789632030884447362481588930136238838958332200745071760256934423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102954462281 : Int) * (1418215070663284114395376191251970176895697467626042600425702909617122899276061504100549260948252467939376025920539161751302184481761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (146011569998948834007105247203056405744144982601892621518827184751088031685258636330156125717679285003329650855311827431707798654860366406956841 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanP6) = N3.frac (146011569998948834007105247203056405744144982601892621518827184751088031685258636330156125717679285003329650855311827431707798654860366406956841) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (146011569998948834007105247203056405744144982601892621518827184751088031685258636330156125717679285003329650855311827431707798654860366406956841 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (146011569998948834007105247203056405744144982601892621518827184751088031685258636330156125717679285003329650855311827431707798654860366406956841 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanP6) / (13 : Rat)) = N3.frac (146011569998948834007105247203056405744144982601892621518827184751088031685258636330156125717679285003329650855311827431707798654860366406956841) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((83500585647725169091004067708692867923048258926230152879477539495147400789632030884447362481588930136238838958332200745071760256934423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (146011569998948834007105247203056405744144982601892621518827184751088031685258636330156125717679285003329650855311827431707798654860366406956841 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanH0) - ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanP6) / (13 : Rat))) = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((83500585647725169091004067708692867923048258926230152879477539495147400789632030884447362481588930136238838958332200745071760256934423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (146011569998948834007105247203056405744144982601892621518827184751088031685258636330156125717679285003329650855311827431707798654860366406956841 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1312298181252255984111740091975698651873915414097074273026763711835419944078995351642308562610330297976433463354540745403902577919863188786319520189566017658739 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanH0) + ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanP6) / (13 : Rat))) = N3.frac (1312298181252255984111740091975698651873915414097074273026763711835419944078995351642308562610330297976433463354540745403902577919863188786319520189566017658739) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51477231141 : Int) * 1099511627776 - (102954462281 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G034082P00AtanUp - q11EdgeS002G034082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1312298181252255984111740091975698651873915414097074273026763711835419944078995351642308562610330297976433463354540745403902577919863188786319520189566017658739 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanH0) + ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P00AtanUp - q11EdgeS002G034082P00AtanDown)) = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082P00AtanSeries.lo = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae6433d4067c142e
  have hBridge52 : q11EdgeS002G034082P00AtanSeries.hi = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_965210314ecad891
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanH0) - ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanP6) / (13 : Rat))) = q11EdgeS002G034082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanH0) + ((q11EdgeS002G034082P00AtanDown * q11EdgeS002G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P00AtanUp - q11EdgeS002G034082P00AtanDown)) = q11EdgeS002G034082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_de84874497098453 : q11EdgeS002G034082P00AtanShifted.lo = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_212e10f8dc506bfc : q11EdgeS002G034082P00AtanShifted.hi = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanShifted_exact : atanS q11EdgeS002G034082P00AtanReduced = q11EdgeS002G034082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P00AtanReduced q11EdgeS002G034082P00AtanRatio q11EdgeS002G034082P00AtanIndex q11EdgeS002G034082P00AtanSeries q11EdgeS002G034082P00AtanShifted
    q11EdgeS002G034082P00AtanIndex_exact q11EdgeS002G034082P00AtanRatio_exact q11EdgeS002G034082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P00AtanSeries.lo = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae6433d4067c142e
  have hBridge5 : q11EdgeS002G034082P00AtanSeries.hi = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_965210314ecad891
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082P00AtanSeries.lo) = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082P00AtanSeries.hi) = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082P00AtanShifted.lo = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de84874497098453
  have hBridge17 : q11EdgeS002G034082P00AtanShifted.hi = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_212e10f8dc506bfc
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082P00AtanSeries.lo) = q11EdgeS002G034082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082P00AtanSeries.hi) = q11EdgeS002G034082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c3b9e101d9015fbc : q11EdgeS002G034082P00AtanPositive.lo = N3.frac (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f773b564e785a892 : q11EdgeS002G034082P00AtanPositive.hi = N3.frac (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P00AtanPositive_exact : atanP q11EdgeS002G034082P00AtanMagnitude = q11EdgeS002G034082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P00AtanMagnitude q11EdgeS002G034082P00AtanReduced q11EdgeS002G034082P00AtanShifted q11EdgeS002G034082P00AtanPositive
    q11EdgeS002G034082P00AtanReduced_exact q11EdgeS002G034082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P00AtanMagnitude = N3.frac (224301828037912844637) (21002846637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt7 : (1 : Int) * 21002846637500000000 < (224301828037912844637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203298981400412844636 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P00AtanShifted.lo = N3.frac (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de84874497098453
  have hBridge24 : q11EdgeS002G034082P00AtanShifted.hi = N3.frac (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_212e10f8dc506bfc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1312298181265039544425284080163206292529918430119114782420976768698188191828661248912775502824722951468478462976440236686844738040620048246726205717895275929459 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P00AtanShifted.hi) = N3.frac (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1312298181252163996822640754210274175568177488561455461687724519483863082952602166182346849669442299617231325404988647723863731468581212873166958158729634848909 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P00AtanShifted.lo) = N3.frac (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P00AtanPositive.lo = N3.frac (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3b9e101d9015fbc
  have hBridge46 : q11EdgeS002G034082P00AtanPositive.hi = N3.frac (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f773b564e785a892
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P00AtanShifted.hi) = q11EdgeS002G034082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P00AtanShifted.lo) = q11EdgeS002G034082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P00AtanValue_exact : atanI q11EdgeS002G034082P00AtanArgument = q11EdgeS002G034082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P00AtanArgument q11EdgeS002G034082P00AtanMagnitude q11EdgeS002G034082P00AtanPositive q11EdgeS002G034082P00AtanValue
    q11EdgeS002G034082P00AtanMagnitude_exact q11EdgeS002G034082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P00AtanArgument = N3.frac (224301828037912844637) (21002846637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt7 : (0 : Int) * 21002846637500000000 ≤ (224301828037912844637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224301828037912844637 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P00AtanPositive.lo = N3.frac (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3b9e101d9015fbc
  have hBridge10 : q11EdgeS002G034082P00AtanPositive.hi = N3.frac (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f773b564e785a892
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1624453685585 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 238574782379850400687450451137875435923369668398669159959601769358394761424483730569721295832135817404375064920140485897025538071876375414087317420987444683646613522703450112 rfl
  have hInt13 : (396085770916863363959148113315808749295847228122545720216589230544438088053874108510133024338950449039410111344483818504485586304841856325361085692606203601972301538520374937 : Int) * 1099511627776 < ((1624453685585 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29515908406843618466629785032304934643173315172257846299079793688678596501059115475218524729355733066282554509906683918629355239231638276980288988582449716353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P00AtanPositive.lo) = N3.frac (1624453685585) 1099511627776 := root129_rdn_cert (1624453685585 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1624453685587 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 240503897126787103714156299481916871170037939737269139099831402611579503749417984171792197498628366223800517261342845350555966816436621054793068823112675856898041201645584383 rfl
  have hInt17 : (396085770917108945541654706867416248111743608565894701764804106587749058322213931324956950339456166425366910696990899154234599777587925673843490094601151802609760847423693159 : Int) * 1099511627776 ≤ (1624453685587 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27586793659906915439923936688263499396505043833657867158850160435493854176124861873147623062863184246857102168704324465098926494671392636274537586457218543101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G034082P00AtanPositive.hi) = N3.frac (1624453685587) 1099511627776 := root129_rup_cert (1624453685587 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P00AtanValue.lo = N3.frac (1624453685585) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082P00AtanValue.hi = N3.frac (1624453685587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624453685585 : Int) * 1099511627776 = (1624453685585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P00AtanPositive.lo) = q11EdgeS002G034082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624453685587 : Int) * 1099511627776 = (1624453685587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P00AtanPositive.hi) = q11EdgeS002G034082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P00 : EV := ⟨⟨((-115137025173 : Rat) / 549755813888), ((-230274050343 : Rat) / 1099511627776)⟩, ⟨((1679268381525 : Rat) / 2199023255552), ((1679268381527 : Rat) / 2199023255552)⟩, ⟨((1624453685585 : Rat) / 1099511627776), ((1624453685587 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082P00AtU_exact : edge q11EdgeS002G034082P00U q11EdgeS002G034082Y = q11EdgeS002G034082P00 := by
  refine q11Edge082_exact q11EdgeS002G034082P00U q11EdgeS002G034082Y q11EdgeS002G034082P00LogArgument q11EdgeS002G034082P00AtanArgument q11EdgeS002G034082P00LogValue q11EdgeS002G034082P00AtanValue q11EdgeS002G034082P00
    q11EdgeS002G034082P00LogArgument_exact q11EdgeS002G034082P00AtanArgument_exact q11EdgeS002G034082P00LogValue_exact q11EdgeS002G034082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P00U = N3.frac (672905484113738533911) (314922578426440445000) := rfl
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
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (672905484113738533911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672905484113738533911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P00LogValue.lo = N3.frac (1679268381525) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082P00LogValue.hi = N3.frac (1679268381527) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1679268381525 : Int) * (2199023255552 : Int) = (1679268381525 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.lo) = N3.frac (1679268381525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1679268381527 : Int) * (2199023255552 : Int) = (1679268381527 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.hi) = N3.frac (1679268381527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P00AtanValue.lo = N3.frac (1624453685585) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082P00AtanValue.hi = N3.frac (1624453685587) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1679268381525 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519754874027 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.lo) - (1 : Rat)) = N3.frac (-519754874027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (672905484113738533911 : Int) * (-519754874027 : Int) * (692522073658141108718943600640000 : Int) = (-349745905127613621432927472629597 : Int) * 314922578426440445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.lo) - (1 : Rat))) = N3.frac (-349745905127613621432927472629597) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1624453685585 : Int) * (2164131480181690964746698752 : Int) = (639715343026188740070703125 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.lo) = N3.frac (639715343026188740070703125) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-349745905127613621432927472629597 : Int) * 2164131480181690964746698752 + (639715343026188740070703125 : Int) * 692522073658141108718943600640000) * (692522073658141108718943600640000 : Int) = (-145036995359233224610302472629597 : Int) * 692522073658141108718943600640000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.lo)) = N3.frac (-145036995359233224610302472629597) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1679268381527 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519754874025 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.hi) - (1 : Rat)) = N3.frac (-519754874025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27700882946325644348757744025600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (672905484113738533911 : Int) * (-519754874025 : Int) * (27700882946325644348757744025600 : Int) = (-13989836205050712418587999822471 : Int) * 314922578426440445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.hi) - (1 : Rat))) = N3.frac (-13989836205050712418587999822471) (27700882946325644348757744025600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1624453685587 : Int) * (2164131480181690964746698752 : Int) = (639715343026976346819609375 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.hi) = N3.frac (639715343026976346819609375) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27700882946325644348757744025600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27700882946325644348757744025600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13989836205050712418587999822471 : Int) * 2164131480181690964746698752 + (639715343026976346819609375 : Int) * 27700882946325644348757744025600) * (27700882946325644348757744025600 : Int) = (-5801479814305415179296999822471 : Int) * 27700882946325644348757744025600 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.hi)) = N3.frac (-5801479814305415179296999822471) (27700882946325644348757744025600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692522073658141108718943600640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-230274050346 : Int) * 692522073658141108718943600640000 ≤ (-145036995359233224610302472629597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100425399423183317023993236553728 rfl
  have hInt80 : (-145036995359233224610302472629597 : Int) * 1099511627776 < ((-230274050346 : Int)+1) * 692522073658141108718943600640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592096674234957791694950364086271 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.lo))) = N3.frac (-230274050346) 1099511627776 := root129_rdn_cert (-230274050346 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27700882946325644348757744025600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-230274050343 : Int)-1) * 27700882946325644348757744025600 < (-5801479814305415179296999822471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18889221983736671452607392251903 rfl
  have hInt84 : (-5801479814305415179296999822471 : Int) * 1099511627776 ≤ (-230274050343 : Int) * 27700882946325644348757744025600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8811660962588972896150351773696 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.hi))) = N3.frac (-230274050343) 1099511627776 := root129_rup_cert (-230274050343 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P00.g.lo = N3.frac (-115137025173) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-230274050346 : Int) * 549755813888 = (-115137025173 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.lo))) = q11EdgeS002G034082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P00.g.hi = N3.frac (-230274050343) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-230274050343 : Int) * 1099511627776 = (-230274050343 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P00AtanValue.hi))) = q11EdgeS002G034082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P00.l.lo = N3.frac (1679268381525) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1679268381525 : Int) * 2199023255552 = (1679268381525 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.lo) = q11EdgeS002G034082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P00.l.hi = N3.frac (1679268381527) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1679268381527 : Int) * 2199023255552 = (1679268381527 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P00LogValue.hi) = q11EdgeS002G034082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P00.a.lo = N3.frac (1624453685585) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1624453685585 : Int) * 1099511627776 = (1624453685585 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082P00AtanValue.lo = q11EdgeS002G034082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P00.a.hi = N3.frac (1624453685587) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1624453685587 : Int) * 1099511627776 = (1624453685587 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082P00AtanValue.hi = q11EdgeS002G034082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P00_exact : edge (q11EdgeS002G034082X - pinnedEdge 0) q11EdgeS002G034082Y = q11EdgeS002G034082P00 := by
  rw [q11EdgeS002G034082P00U_exact]
  exact q11EdgeS002G034082P00AtU_exact

end Li2Lean.P0.Q11Data
end
