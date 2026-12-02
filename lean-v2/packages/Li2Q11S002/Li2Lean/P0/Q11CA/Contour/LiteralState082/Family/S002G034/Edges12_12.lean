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
def q11EdgeS002G034082F03U : Rat := ((1853865153212890202661 : Rat) / 314922578426440445000)
def q11EdgeS002G034082F03LogArgument : Rat := ((3440786082398957970809650032655041651480921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082F03AtanArgument : Rat := ((617955051070963400887 : Rat) / 21002846637500000000)
theorem q11EdgeS002G034082F03U_exact : q11EdgeS002G034082X + frequencyEdge 3 = q11EdgeS002G034082F03U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 2 + (7 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (1853865153212890202661 : Int) * 314922578426440445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G034082X + frequencyEdge 3) = N3.frac (1853865153212890202661) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082F03U = N3.frac (1853865153212890202661) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1853865153212890202661 : Int) * 314922578426440445000 = (1853865153212890202661 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X + frequencyEdge 3) = q11EdgeS002G034082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082F03LogArgument_exact : q11EdgeS002G034082F03U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082F03LogArgument := by
  have hBridge1 : q11EdgeS002G034082F03U = N3.frac (1853865153212890202661) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853865153212890202661 : Int) * (1853865153212890202661 : Int) * (99176230402757532787585873131798025000000 : Int) = (3436816006297052865301993782655041651480921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082F03U * q11EdgeS002G034082F03U) = N3.frac (3436816006297052865301993782655041651480921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03U ^ 2) = (q11EdgeS002G034082F03U * q11EdgeS002G034082F03U) := pow_two q11EdgeS002G034082F03U
  have hBridge8 : (q11EdgeS002G034082F03U ^ 2) = N3.frac (3436816006297052865301993782655041651480921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3436816006297052865301993782655041651480921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (3440786082398957970809650032655041651480921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082F03U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (3440786082398957970809650032655041651480921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082F03LogArgument = N3.frac (3440786082398957970809650032655041651480921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3440786082398957970809650032655041651480921 : Int) * 99176230402757532787585873131798025000000 = (3440786082398957970809650032655041651480921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082F03U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082F03AtanArgument_exact : q11EdgeS002G034082F03U / q11EdgeS002G034082Y = q11EdgeS002G034082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G034082F03U = N3.frac (1853865153212890202661) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1853865153212890202661 : Int) * 62984515685288089 * (21002846637500000000 : Int) = (617955051070963400887 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082F03U / q11EdgeS002G034082Y) = N3.frac (617955051070963400887) (21002846637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082F03AtanArgument = N3.frac (617955051070963400887) (21002846637500000000) := rfl
  have hInt10 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (617955051070963400887 : Int) * 21002846637500000000 = (617955051070963400887 : Int) * 21002846637500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082F03U / q11EdgeS002G034082Y) = q11EdgeS002G034082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082F03LogK : Int := 5
def q11EdgeS002G034082F03LogDown : Rat := ((1192064964471 : Rat) / 1099511627776)
def q11EdgeS002G034082F03LogUp : Rat := ((149008120559 : Rat) / 137438953472)
def q11EdgeS002G034082F03LogY : Rat := ((92553336695 : Rat) / 2291576592247)
theorem q11EdgeS002G034082F03LogK_exact : logRed q11EdgeS002G034082F03LogArgument = q11EdgeS002G034082F03LogK := by
  have hBridge1 : q11EdgeS002G034082F03LogArgument = N3.frac (3440786082398957970809650032655041651480921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41224013315885815662336305984155996637481 : Int) * 3440786082398957970809650032655041651480921 + (-1430211762454578803039086787445964998413681 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082F03LogArgument.num = (3440786082398957970809650032655041651480921 : Int) ∧ q11EdgeS002G034082F03LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (41224013315885815662336305984155996637481) (-1430211762454578803039086787445964998413681) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3440786082398957970809650032655041651480921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3440786082398957970809650032655041651480921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3440786082398957970809650032655041651480921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3173639372888241049202747940217536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3440786082398957970809650032655041651480921 : Int) * 1 * (3173639372888241049202747940217536800000000 : Int) = (3440786082398957970809650032655041651480921 : Int) * 99176230402757532787585873131798025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082F03LogArgument / pow2z (5 : Int)) = N3.frac (3440786082398957970809650032655041651480921) (3173639372888241049202747940217536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3173639372888241049202747940217536800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3173639372888241049202747940217536799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3440786082398957970809650032655041651480921 : Int) * 3 ≤ (4 : Int) * 3173639372888241049202747940217536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2372199244356090284382041662905022245557237 rfl
  have hBridge42 : (q11EdgeS002G034082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3173639372888241049202747940217536800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3173639372888241049202747940217536799999999 rfl
  have hInt45 : (2 : Int) * 3173639372888241049202747940217536800000000 ≤ (3440786082398957970809650032655041651480921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3975079501420391814023454217530051354442763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G034082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3440786082398957970809650032655041651480921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G034082F03LogDown_exact : rdn (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK) = q11EdgeS002G034082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogArgument = N3.frac (3440786082398957970809650032655041651480921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3173639372888241049202747940217536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3440786082398957970809650032655041651480921 : Int) * 1 * (3173639372888241049202747940217536800000000 : Int) = (3440786082398957970809650032655041651480921 : Int) * 99176230402757532787585873131798025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK) = N3.frac (3440786082398957970809650032655041651480921) (3173639372888241049202747940217536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3173639372888241049202747940217536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192064964471 : Int) * 3173639372888241049202747940217536800000000 ≤ (3440786082398957970809650032655041651480921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1696554559570713822449963809731696917661696 rfl
  have hInt18 : (3440786082398957970809650032655041651480921 : Int) * 1099511627776 < ((1192064964471 : Int)+1) * 3173639372888241049202747940217536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477084813317527226752784130485839882338303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK)) = N3.frac (1192064964471) 1099511627776 := root129_rdn_cert (1192064964471 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F03LogDown = N3.frac (1192064964471) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192064964471 : Int) * 1099511627776 = (1192064964471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK)) = q11EdgeS002G034082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F03LogUp_exact : rup (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK) = q11EdgeS002G034082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogArgument = N3.frac (3440786082398957970809650032655041651480921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3173639372888241049202747940217536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3440786082398957970809650032655041651480921 : Int) * 1 * (3173639372888241049202747940217536800000000 : Int) = (3440786082398957970809650032655041651480921 : Int) * 99176230402757532787585873131798025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK) = N3.frac (3440786082398957970809650032655041651480921) (3173639372888241049202747940217536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3173639372888241049202747940217536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192064964472 : Int)-1) * 3173639372888241049202747940217536800000000 < (3440786082398957970809650032655041651480921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1696554559570713822449963809731696917661695 rfl
  have hInt18 : (3440786082398957970809650032655041651480921 : Int) * 1099511627776 ≤ (1192064964472 : Int) * 3173639372888241049202747940217536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1477084813317527226752784130485839882338304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK)) = N3.frac (1192064964472) 1099511627776 := root129_rup_cert (1192064964472 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F03LogUp = N3.frac (149008120559) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192064964472 : Int) * 137438953472 = (149008120559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082F03LogArgument / pow2z q11EdgeS002G034082F03LogK)) = q11EdgeS002G034082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F03LogY_exact : logCoordinate q11EdgeS002G034082F03LogDown = q11EdgeS002G034082F03LogY := by
  have hBridge1 : q11EdgeS002G034082F03LogDown = N3.frac (1192064964471) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192064964471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92553336695 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082F03LogDown - (1 : Rat)) = N3.frac (92553336695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192064964471 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291576592247 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082F03LogDown + (1 : Rat)) = N3.frac (2291576592247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92553336695 : Int) * 1099511627776 * (2291576592247 : Int) = (92553336695 : Int) * 1099511627776 * (2291576592247 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082F03LogDown - (1 : Rat)) / (q11EdgeS002G034082F03LogDown + (1 : Rat))) = N3.frac (92553336695) (2291576592247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082F03LogDown = ((q11EdgeS002G034082F03LogDown - (1 : Rat)) / (q11EdgeS002G034082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082F03LogDown = N3.frac (92553336695) (2291576592247) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt23 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92553336695 : Int) * 2291576592247 = (92553336695 : Int) * 2291576592247 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082F03LogDown = q11EdgeS002G034082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082F03LogH0 : Rat := ((2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732 : Rat) / 2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957)
def q11EdgeS002G034082F03LogH1 : Rat := ((175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151 : Rat) / 526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773)
def q11EdgeS002G034082F03LogH2 : Rat := ((100472190600747870785627570791786085106906877014985669564251047168760963871072 : Rat) / 501775559008163809261126853522635666691232012243418335010504271625970032980985)
def q11EdgeS002G034082F03LogH3 : Rat := ((2733531570702806078714046187262442562614890100816719 : Rat) / 19110442546832826812118355355065893087796293682322133)
def q11EdgeS002G034082F03LogH4 : Rat := ((57841651140678508607306324 : Rat) / 519881004535302956750391891)
def q11EdgeS002G034082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F03LogP1 : Rat := ((8566120133378033523025 : Rat) / 5251323278134373300509009)
def q11EdgeS002G034082F03LogP2 : Rat := ((73378414139464498834209652469180693205150625 : Rat) / 27576396171475940565827352604712688438378490162081)
def q11EdgeS002G034082F03LogP3 : Rat := ((628568310715418213713607571340394178393922335797687894844530640625 : Rat) / 144812571142327217679978889905522558929648488381938913422944955736210687729)
def q11EdgeS002G034082F03LogP4 : Rat := ((5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625 : Rat) / 760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561)
def q11EdgeS002G034082F03LogP5 : Rat := ((46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625 : Rat) / 3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049)
def q11EdgeS002G034082F03LogP6 : Rat := ((395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625 : Rat) / 20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441)
theorem q11EdgeS002G034082F03LogH6_exact : hsum (q11EdgeS002G034082F03LogY ^ 2) 6 0 = q11EdgeS002G034082F03LogH6 := by
  have hBridge1 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt2 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge6 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge8 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082F03LogH5_exact : hsum (q11EdgeS002G034082F03LogY ^ 2) 5 1 = q11EdgeS002G034082F03LogH5 := by
  have hBridge1 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt2 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge6 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge8 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8566120133378033523025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5251323278134373300509009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH6)) = q11EdgeS002G034082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 5 0 q11EdgeS002G034082F03LogH6 q11EdgeS002G034082F03LogH5 q11EdgeS002G034082F03LogH6_exact hBridge32
theorem q11EdgeS002G034082F03LogH4_exact : hsum (q11EdgeS002G034082F03LogY ^ 2) 4 2 = q11EdgeS002G034082F03LogH4 := by
  have hBridge1 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt2 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge6 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge8 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogH4 = N3.frac (57841651140678508607306324) (519881004535302956750391891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57764556059478106305599099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8566120133378033523025 : Int) * (1 : Int) * (57764556059478106305599099 : Int) = (8566120133378033523025 : Int) * 5251323278134373300509009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH5) = N3.frac (8566120133378033523025) (57764556059478106305599099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57764556059478106305599099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519881004535302956750391891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57764556059478106305599099 + (8566120133378033523025 : Int) * 9) * (519881004535302956750391891 : Int) = (57841651140678508607306324 : Int) * 9 * 57764556059478106305599099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH5)) = N3.frac (57841651140678508607306324) (519881004535302956750391891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519881004535302956750391891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519881004535302956750391891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57841651140678508607306324 : Int) * 519881004535302956750391891 = (57841651140678508607306324 : Int) * 519881004535302956750391891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH5)) = q11EdgeS002G034082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 4 1 q11EdgeS002G034082F03LogH5 q11EdgeS002G034082F03LogH4 q11EdgeS002G034082F03LogH5_exact hBridge32
theorem q11EdgeS002G034082F03LogH3_exact : hsum (q11EdgeS002G034082F03LogY ^ 2) 3 3 = q11EdgeS002G034082F03LogH3 := by
  have hBridge1 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt2 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge6 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge8 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogH3 = N3.frac (2733531570702806078714046187262442562614890100816719) (19110442546832826812118355355065893087796293682322133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F03LogH4 = N3.frac (57841651140678508607306324) (519881004535302956750391891) := rfl
  have hInt19 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519881004535302956750391891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2730063220976118116016907907866556155399470526046019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8566120133378033523025 : Int) * (57841651140678508607306324 : Int) * (2730063220976118116016907907866556155399470526046019 : Int) = (495478532383994671019754199412343887917082110100 : Int) * 5251323278134373300509009 * 519881004535302956750391891 := rfl
  have hBridge23 : ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH4) = N3.frac (495478532383994671019754199412343887917082110100) (2730063220976118116016907907866556155399470526046019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2730063220976118116016907907866556155399470526046019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19110442546832826812118355355065893087796293682322133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2730063220976118116016907907866556155399470526046019 + (495478532383994671019754199412343887917082110100 : Int) * 7) * (19110442546832826812118355355065893087796293682322133 : Int) = (2733531570702806078714046187262442562614890100816719 : Int) * 7 * 2730063220976118116016907907866556155399470526046019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH4)) = N3.frac (2733531570702806078714046187262442562614890100816719) (19110442546832826812118355355065893087796293682322133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19110442546832826812118355355065893087796293682322133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19110442546832826812118355355065893087796293682322133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2733531570702806078714046187262442562614890100816719 : Int) * 19110442546832826812118355355065893087796293682322133 = (2733531570702806078714046187262442562614890100816719 : Int) * 19110442546832826812118355355065893087796293682322133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH4)) = q11EdgeS002G034082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 3 2 q11EdgeS002G034082F03LogH4 q11EdgeS002G034082F03LogH3 q11EdgeS002G034082F03LogH4_exact hBridge32
theorem q11EdgeS002G034082F03LogH2_exact : hsum (q11EdgeS002G034082F03LogY ^ 2) 2 4 = q11EdgeS002G034082F03LogH2 := by
  have hBridge1 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt2 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge6 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge8 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogH2 = N3.frac (100472190600747870785627570791786085106906877014985669564251047168760963871072) (501775559008163809261126853522635666691232012243418335010504271625970032980985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F03LogH3 = N3.frac (2733531570702806078714046187262442562614890100816719) (19110442546832826812118355355065893087796293682322133) := rfl
  have hInt19 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19110442546832826812118355355065893087796293682322133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100355111801632761852225370704527133338246402448683667002100854325194006596197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8566120133378033523025 : Int) * (2733531570702806078714046187262442562614890100816719 : Int) * (100355111801632761852225370704527133338246402448683667002100854325194006596197 : Int) = (23415759823021786680440017451790353732094913260400512430038568713391454975 : Int) * 5251323278134373300509009 * 19110442546832826812118355355065893087796293682322133 := rfl
  have hBridge23 : ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH3) = N3.frac (23415759823021786680440017451790353732094913260400512430038568713391454975) (100355111801632761852225370704527133338246402448683667002100854325194006596197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100355111801632761852225370704527133338246402448683667002100854325194006596197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501775559008163809261126853522635666691232012243418335010504271625970032980985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100355111801632761852225370704527133338246402448683667002100854325194006596197 + (23415759823021786680440017451790353732094913260400512430038568713391454975 : Int) * 5) * (501775559008163809261126853522635666691232012243418335010504271625970032980985 : Int) = (100472190600747870785627570791786085106906877014985669564251047168760963871072 : Int) * 5 * 100355111801632761852225370704527133338246402448683667002100854325194006596197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH3)) = N3.frac (100472190600747870785627570791786085106906877014985669564251047168760963871072) (501775559008163809261126853522635666691232012243418335010504271625970032980985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501775559008163809261126853522635666691232012243418335010504271625970032980985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501775559008163809261126853522635666691232012243418335010504271625970032980985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100472190600747870785627570791786085106906877014985669564251047168760963871072 : Int) * 501775559008163809261126853522635666691232012243418335010504271625970032980985 = (100472190600747870785627570791786085106906877014985669564251047168760963871072 : Int) * 501775559008163809261126853522635666691232012243418335010504271625970032980985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH3)) = q11EdgeS002G034082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 2 3 q11EdgeS002G034082F03LogH3 q11EdgeS002G034082F03LogH2 q11EdgeS002G034082F03LogH3_exact hBridge32
theorem q11EdgeS002G034082F03LogH1_exact : hsum (q11EdgeS002G034082F03LogY ^ 2) 1 5 = q11EdgeS002G034082F03LogH1 := by
  have hBridge1 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt2 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge6 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge8 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogH1 = N3.frac (175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151) (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F03LogH2 = N3.frac (100472190600747870785627570791786085106906877014985669564251047168760963871072) (501775559008163809261126853522635666691232012243418335010504271625970032980985) := rfl
  have hInt19 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501775559008163809261126853522635666691232012243418335010504271625970032980985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8566120133378033523025 : Int) * (100472190600747870785627570791786085106906877014985669564251047168760963871072 : Int) * (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) = (172131370949932311394497373998451959957103587807872035447878332120783656247445526877770418008686560 : Int) * 5251323278134373300509009 * 501775559008163809261126853522635666691232012243418335010504271625970032980985 := rfl
  have hBridge23 : ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH2) = N3.frac (172131370949932311394497373998451959957103587807872035447878332120783656247445526877770418008686560) (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 + (172131370949932311394497373998451959957103587807872035447878332120783656247445526877770418008686560 : Int) * 3) * (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) = (175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151 : Int) * 3 * 526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH2)) = N3.frac (175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151) (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151 : Int) * 526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 = (175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151 : Int) * 526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH2)) = q11EdgeS002G034082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 1 4 q11EdgeS002G034082F03LogH2 q11EdgeS002G034082F03LogH1 q11EdgeS002G034082F03LogH2_exact hBridge32
theorem q11EdgeS002G034082F03LogH0_exact : hsum (q11EdgeS002G034082F03LogY ^ 2) 0 6 = q11EdgeS002G034082F03LogH0 := by
  have hBridge1 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt2 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge6 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge8 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F03LogH0 = N3.frac (2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732) (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F03LogH1 = N3.frac (175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151) (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773) := rfl
  have hInt19 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8566120133378033523025 : Int) * (175837842932180495083980324035364292348181503735031064672133831424372014353001711506721581899216566151 : Int) * (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) = (1506248086551115691773560168196983643807925273208533404277486646920564547868659736355266610517228044806369327072505494126775 : Int) * 5251323278134373300509009 * 526997134683691688317757479984097521164673200441669577910057859276753692090262797939531434443623638773 := rfl
  have hBridge23 : ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH1) = N3.frac (1506248086551115691773560168196983643807925273208533404277486646920564547868659736355266610517228044806369327072505494126775) (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 + (1506248086551115691773560168196983643807925273208533404277486646920564547868659736355266610517228044806369327072505494126775 : Int) * 1) * (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) = (2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732 : Int) * 1 * 2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH1)) = N3.frac (2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732) (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732 : Int) * 2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 = (2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732 : Int) * 2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F03LogY ^ 2) * q11EdgeS002G034082F03LogH1)) = q11EdgeS002G034082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 0 5 q11EdgeS002G034082F03LogH1 q11EdgeS002G034082F03LogH0 q11EdgeS002G034082F03LogH1_exact hBridge32
theorem q11EdgeS002G034082F03LogP0_exact : (q11EdgeS002G034082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F03LogP0 := by
  have hBridge1 : q11EdgeS002G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082F03LogP1_exact : (q11EdgeS002G034082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F03LogP1 := by
  have hBridge1 : q11EdgeS002G034082F03LogP1 = N3.frac (8566120133378033523025) (5251323278134373300509009) := rfl
  have hBridge2 : q11EdgeS002G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt4 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge8 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge10 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8566120133378033523025 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 1 * 5251323278134373300509009 := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogP0 * (q11EdgeS002G034082F03LogY ^ 2)) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8566120133378033523025 : Int) * 5251323278134373300509009 = (8566120133378033523025 : Int) * 5251323278134373300509009 := rfl
  have hBridge19 : (q11EdgeS002G034082F03LogP0 * (q11EdgeS002G034082F03LogY ^ 2)) = q11EdgeS002G034082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 0 q11EdgeS002G034082F03LogP0 q11EdgeS002G034082F03LogP1 q11EdgeS002G034082F03LogP0_exact hBridge19
theorem q11EdgeS002G034082F03LogP2_exact : (q11EdgeS002G034082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F03LogP2 := by
  have hBridge1 : q11EdgeS002G034082F03LogP2 = N3.frac (73378414139464498834209652469180693205150625) (27576396171475940565827352604712688438378490162081) := rfl
  have hBridge2 : q11EdgeS002G034082F03LogP1 = N3.frac (8566120133378033523025) (5251323278134373300509009) := rfl
  have hBridge3 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt4 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge8 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge10 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge9.trans hBridge8
  have hInt11 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27576396171475940565827352604712688438378490162081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8566120133378033523025 : Int) * (8566120133378033523025 : Int) * (27576396171475940565827352604712688438378490162081 : Int) = (73378414139464498834209652469180693205150625 : Int) * 5251323278134373300509009 * 5251323278134373300509009 := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogP1 * (q11EdgeS002G034082F03LogY ^ 2)) = N3.frac (73378414139464498834209652469180693205150625) (27576396171475940565827352604712688438378490162081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27576396171475940565827352604712688438378490162081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27576396171475940565827352604712688438378490162081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73378414139464498834209652469180693205150625 : Int) * 27576396171475940565827352604712688438378490162081 = (73378414139464498834209652469180693205150625 : Int) * 27576396171475940565827352604712688438378490162081 := rfl
  have hBridge19 : (q11EdgeS002G034082F03LogP1 * (q11EdgeS002G034082F03LogY ^ 2)) = q11EdgeS002G034082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 1 q11EdgeS002G034082F03LogP1 q11EdgeS002G034082F03LogP2 q11EdgeS002G034082F03LogP1_exact hBridge19
theorem q11EdgeS002G034082F03LogP3_exact : (q11EdgeS002G034082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F03LogP3 := by
  have hBridge1 : q11EdgeS002G034082F03LogP3 = N3.frac (628568310715418213713607571340394178393922335797687894844530640625) (144812571142327217679978889905522558929648488381938913422944955736210687729) := rfl
  have hBridge2 : q11EdgeS002G034082F03LogP2 = N3.frac (73378414139464498834209652469180693205150625) (27576396171475940565827352604712688438378490162081) := rfl
  have hBridge3 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt4 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge8 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge10 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge9.trans hBridge8
  have hInt11 : (27576396171475940565827352604712688438378490162081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144812571142327217679978889905522558929648488381938913422944955736210687729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73378414139464498834209652469180693205150625 : Int) * (8566120133378033523025 : Int) * (144812571142327217679978889905522558929648488381938913422944955736210687729 : Int) = (628568310715418213713607571340394178393922335797687894844530640625 : Int) * 27576396171475940565827352604712688438378490162081 * 5251323278134373300509009 := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogP2 * (q11EdgeS002G034082F03LogY ^ 2)) = N3.frac (628568310715418213713607571340394178393922335797687894844530640625) (144812571142327217679978889905522558929648488381938913422944955736210687729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144812571142327217679978889905522558929648488381938913422944955736210687729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144812571142327217679978889905522558929648488381938913422944955736210687729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (628568310715418213713607571340394178393922335797687894844530640625 : Int) * 144812571142327217679978889905522558929648488381938913422944955736210687729 = (628568310715418213713607571340394178393922335797687894844530640625 : Int) * 144812571142327217679978889905522558929648488381938913422944955736210687729 := rfl
  have hBridge19 : (q11EdgeS002G034082F03LogP2 * (q11EdgeS002G034082F03LogY ^ 2)) = q11EdgeS002G034082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 2 q11EdgeS002G034082F03LogP2 q11EdgeS002G034082F03LogP3 q11EdgeS002G034082F03LogP2_exact hBridge19
theorem q11EdgeS002G034082F03LogP4_exact : (q11EdgeS002G034082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F03LogP4 := by
  have hBridge1 : q11EdgeS002G034082F03LogP4 = N3.frac (5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625) (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561) := rfl
  have hBridge2 : q11EdgeS002G034082F03LogP3 = N3.frac (628568310715418213713607571340394178393922335797687894844530640625) (144812571142327217679978889905522558929648488381938913422944955736210687729) := rfl
  have hBridge3 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt4 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge8 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge10 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge9.trans hBridge8
  have hInt11 : (144812571142327217679978889905522558929648488381938913422944955736210687729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (628568310715418213713607571340394178393922335797687894844530640625 : Int) * (8566120133378033523025 : Int) * (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 : Int) = (5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625 : Int) * 144812571142327217679978889905522558929648488381938913422944955736210687729 * 5251323278134373300509009 := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogP3 * (q11EdgeS002G034082F03LogY ^ 2)) = N3.frac (5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625) (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625 : Int) * 760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 = (5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625 : Int) * 760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 := rfl
  have hBridge19 : (q11EdgeS002G034082F03LogP3 * (q11EdgeS002G034082F03LogY ^ 2)) = q11EdgeS002G034082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 3 q11EdgeS002G034082F03LogP3 q11EdgeS002G034082F03LogP4 q11EdgeS002G034082F03LogP3_exact hBridge19
theorem q11EdgeS002G034082F03LogP5_exact : (q11EdgeS002G034082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F03LogP5 := by
  have hBridge1 : q11EdgeS002G034082F03LogP5 = N3.frac (46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625) (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049) := rfl
  have hBridge2 : q11EdgeS002G034082F03LogP4 = N3.frac (5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625) (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561) := rfl
  have hBridge3 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt4 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge8 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge10 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge9.trans hBridge8
  have hInt11 : (760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5384391661622763486968652918436591806272294958265415687727957854130673855853028937890625 : Int) * (8566120133378033523025 : Int) * (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 : Int) = (46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625 : Int) * 760457625806192912435436479053531776572400000637329838254051744988100565786815004241748101650250561 * 5251323278134373300509009 := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogP4 * (q11EdgeS002G034082F03LogY ^ 2)) = N3.frac (46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625) (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625 : Int) * 3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 = (46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625 : Int) * 3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 := rfl
  have hBridge19 : (q11EdgeS002G034082F03LogP4 * (q11EdgeS002G034082F03LogY ^ 2)) = q11EdgeS002G034082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 4 q11EdgeS002G034082F03LogP4 q11EdgeS002G034082F03LogP5 q11EdgeS002G034082F03LogP4_exact hBridge19
theorem q11EdgeS002G034082F03LogP6_exact : (q11EdgeS002G034082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F03LogP6 := by
  have hBridge1 : q11EdgeS002G034082F03LogP6 = N3.frac (395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625) (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441) := rfl
  have hBridge2 : q11EdgeS002G034082F03LogP5 = N3.frac (46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625) (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049) := rfl
  have hBridge3 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hInt4 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge8 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge10 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge9.trans hBridge8
  have hInt11 : (3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46123345818619558306009147874023989496106974297710736035785521236692145694865108760341870910461191880869140625 : Int) * (8566120133378033523025 : Int) * (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 : Int) = (395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625 : Int) * 3993408832430859558707646332278715911223992203913480248454457671751602129105938175675650055108329594193426531181313687804049 * 5251323278134373300509009 := rfl
  have hBridge15 : (q11EdgeS002G034082F03LogP5 * (q11EdgeS002G034082F03LogY ^ 2)) = N3.frac (395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625) (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625 : Int) * 20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 = (395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625 : Int) * 20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 := rfl
  have hBridge19 : (q11EdgeS002G034082F03LogP5 * (q11EdgeS002G034082F03LogY ^ 2)) = q11EdgeS002G034082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03LogY ^ 2) 5 q11EdgeS002G034082F03LogP5 q11EdgeS002G034082F03LogP6 q11EdgeS002G034082F03LogP5_exact hBridge19
def q11EdgeS002G034082F03LogPositive : QI := ⟨((487435063801 : Rat) / 137438953472), ((1949740255205 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082F03LogPositive_exact : logPos q11EdgeS002G034082F03LogArgument q11EdgeS002G034082F03LogK = q11EdgeS002G034082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082F03LogArgument q11EdgeS002G034082F03LogK q11EdgeS002G034082F03LogDown q11EdgeS002G034082F03LogUp q11EdgeS002G034082F03LogY q11EdgeS002G034082F03LogH0 q11EdgeS002G034082F03LogP6 q11EdgeS002G034082F03LogPositive
    q11EdgeS002G034082F03LogDown_exact q11EdgeS002G034082F03LogUp_exact q11EdgeS002G034082F03LogY_exact q11EdgeS002G034082F03LogH0_exact q11EdgeS002G034082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F03LogDown = N3.frac (1192064964471) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082F03LogUp = N3.frac (149008120559) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G034082F03LogY = N3.frac (92553336695) (2291576592247) := rfl
  have hBridge7 : q11EdgeS002G034082F03LogH0 = N3.frac (2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732) (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957) := rfl
  have hBridge8 : q11EdgeS002G034082F03LogP6 = N3.frac (395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625) (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192064964471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192064964470 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291576592247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291576592246 rfl
  have hInt15 : (0 : Int) * 2291576592247 ≤ (92553336695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92553336695 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G034082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92553336695 : Int) * (2768938568961136789876172468437347110122034522585250345583216653170780840018283815479580754800589636820850955435722891142332732 : Int) * (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 : Int) = (256274503660831569683360857829171047595709903707246257075628557042046318422267151930150890496501210241207987874854901174615154512515200740 : Int) * 2291576592247 * 2767432320874585674184398908269150126478226597312041812178939166523860275470415155743225488190072408776044586108650385648205957 := rfl
  have hBridge21 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0) = N3.frac (256274503660831569683360857829171047595709903707246257075628557042046318422267151930150890496501210241207987874854901174615154512515200740) (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (256274503660831569683360857829171047595709903707246257075628557042046318422267151930150890496501210241207987874854901174615154512515200740 : Int) * (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 : Int) = (512549007321663139366721715658342095191419807414492514151257114084092636844534303860301780993002420482415975749709802349230309025030401480 : Int) * 1 * 6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) = N3.frac (512549007321663139366721715658342095191419807414492514151257114084092636844534303860301780993002420482415975749709802349230309025030401480) (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48055921155051992646193663276546698032172529267791713212980059119023250647846598783869019785675833735893153839123096559964115851893095888793413285381600401899927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92553336695 : Int) * (395098121235634535586185490754441083346277955285912385782427676671501470626145969605575616085810483949590691740486190454472900390625 : Int) * (48055921155051992646193663276546698032172529267791713212980059119023250647846598783869019785675833735893153839123096559964115851893095888793413285381600401899927 : Int) = (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375 : Int) * 2291576592247 * 20970680760851581651285833438413433214578939661201913305572457397726313339217509073369996722567955322096809441735292707098615080128091116407151177441 := rfl
  have hBridge31 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) = N3.frac (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375) (48055921155051992646193663276546698032172529267791713212980059119023250647846598783869019785675833735893153839123096559964115851893095888793413285381600401899927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291576592247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92553336695 : Int) * (92553336695 : Int) * (5251323278134373300509009 : Int) = (8566120133378033523025 : Int) * 2291576592247 * 2291576592247 := rfl
  have hBridge36 : (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) = N3.frac (8566120133378033523025) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G034082F03LogY ^ 2) = (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogY) := pow_two q11EdgeS002G034082F03LogY
  have hBridge38 : (q11EdgeS002G034082F03LogY ^ 2) = N3.frac (8566120133378033523025) (5251323278134373300509009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5251323278134373300509009 - (8566120133378033523025 : Int) * 1) * (5251323278134373300509009 : Int) = (5242757158000995266985984 : Int) * 1 * 5251323278134373300509009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2)) = N3.frac (5242757158000995266985984) (5251323278134373300509009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48055921155051992646193663276546698032172529267791713212980059119023250647846598783869019785675833735893153839123096559964115851893095888793413285381600401899927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5251323278134373300509009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47977530857610513234944648013657876297105899919400835040296869588980705804714033660973869020154311031522726695734907886931355970836170239329940181506494249828352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5242757158000995266985984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375 : Int) * 5251323278134373300509009 * (47977530857610513234944648013657876297105899919400835040296869588980705804714033660973869020154311031522726695734907886931355970836170239329940181506494249828352 : Int) = (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375 : Int) * 48055921155051992646193663276546698032172529267791713212980059119023250647846598783869019785675833735893153839123096559964115851893095888793413285381600401899927 * (5242757158000995266985984 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))) = N3.frac (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375) (47977530857610513234944648013657876297105899919400835040296869588980705804714033660973869020154311031522726695734907886931355970836170239329940181506494249828352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47977530857610513234944648013657876297105899919400835040296869588980705804714033660973869020154311031522726695734907886931355970836170239329940181506494249828352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375 : Int) * (23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 : Int) = (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375 : Int) * 1 * 47977530857610513234944648013657876297105899919400835040296869588980705804714033660973869020154311031522726695734907886931355970836170239329940181506494249828352 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2)))) = N3.frac (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375) (23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G034082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G034082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G034082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G034082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149008120559 : Int) * 1099511627776 - (1192064964471 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G034082F03LogUp - q11EdgeS002G034082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192064964471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192064964471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192064964471 : Int) = (1 : Int) * 1099511627776 * (1192064964471 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G034082F03LogUp - q11EdgeS002G034082F03LogDown) / q11EdgeS002G034082F03LogDown) = N3.frac (1) (1192064964471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((512549007321663139366721715658342095191419807414492514151257114084092636844534303860301780993002420482415975749709802349230309025030401480 : Int) * 23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 - (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375 : Int) * 6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379) * (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 : Int) = (149287220942330772489030880976546350065865746711363376376664114586974375005634267868573965861434063245892884932237603755533635122742545846107998142910624501417365 : Int) * 6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 * 23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) = N3.frac (149287220942330772489030880976546350065865746711363376376664114586974375005634267868573965861434063245892884932237603755533635122742545846107998142910624501417365) (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G034082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((149287220942330772489030880976546350065865746711363376376664114586974375005634267868573965861434063245892884932237603755533635122742545846107998142910624501417365 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552) * (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 : Int) = (624749097151477569201802986491280827565103607347043404146718299382017672981175014036863369279741376023766319967309262721272783932520860469040232300743634718867513353993164349317 : Int) * 1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) + ((q11EdgeS002G034082F03LogK : Rat) * L2.lo)) = N3.frac (624749097151477569201802986491280827565103607347043404146718299382017672981175014036863369279741376023766319967309262721272783932520860469040232300743634718867513353993164349317) (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (615711646006001586515122982841942745812859048965644049683809826391919057827163431982497985758646991571208325928597984548952401625730851404734232329333342872797184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((512549007321663139366721715658342095191419807414492514151257114084092636844534303860301780993002420482415975749709802349230309025030401480 : Int) * 23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 + (36567649442283612604078184916519595153488620870633204031591759773464072522049340395122076344872075732947360700095173948130725418606712646484375 : Int) * 6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379) * (615711646006001586515122982841942745812859048965644049683809826391919057827163431982497985758646991571208325928597984548952401625730851404734232329333342872797184 : Int) = (49762406980776926040149631696074230364635407951793676671303909554829265290255090994013711419010828031564214014179088876475727645799777952746570869448124020003705 : Int) * 6341783127143989281915529891303486195913823549312207106050591837006266190878068647464402434782719074319187028842594605232038163111265415379 * 23988765428805256617472324006828938148552949959700417520148434794490352902357016830486934510077155515761363347867453943465677985418085119664970090753247124914176 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) = N3.frac (49762406980776926040149631696074230364635407951793676671303909554829265290255090994013711419010828031564214014179088876475727645799777952746570869448124020003705) (615711646006001586515122982841942745812859048965644049683809826391919057827163431982497985758646991571208325928597984548952401625730851404734232329333342872797184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (615711646006001586515122982841942745812859048965644049683809826391919057827163431982497985758646991571208325928597984548952401625730851404734232329333342872797184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192064964471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((49762406980776926040149631696074230364635407951793676671303909554829265290255090994013711419010828031564214014179088876475727645799777952746570869448124020003705 : Int) * 1192064964471 + (1 : Int) * 615711646006001586515122982841942745812859048965644049683809826391919057827163431982497985758646991571208325928597984548952401625730851404734232329333342872797184) * (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 : Int) = (149287220943880303518032997138287855900599708400646086496250463473465778201724148051873201008435296498266660960377269573665339883106434837552739371336935854226027 : Int) * 615711646006001586515122982841942745812859048965644049683809826391919057827163431982497985758646991571208325928597984548952401625730851404734232329333342872797184 * 1192064964471 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) + ((q11EdgeS002G034082F03LogUp - q11EdgeS002G034082F03LogDown) / q11EdgeS002G034082F03LogDown)) = N3.frac (149287220943880303518032997138287855900599708400646086496250463473465778201724148051873201008435296498266660960377269573665339883106434837552739371336935854226027) (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G034082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((149287220943880303518032997138287855900599708400646086496250463473465778201724148051873201008435296498266660960377269573665339883106434837552739371336935854226027 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552) * (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 : Int) = (624749097151625343997167155693306386955406342335438317944743357615371866090815805699001165778460465983112256343358244453803361558681754744674905157342705661162556868715988459643 : Int) * 1847134938018004759545368948525828237438577146896932149051429479175757173481490295947493957275940974713624977785793953646857204877192554214202696988000028618391552 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) + ((q11EdgeS002G034082F03LogUp - q11EdgeS002G034082F03LogDown) / q11EdgeS002G034082F03LogDown)) + ((q11EdgeS002G034082F03LogK : Rat) * L2.hi)) = N3.frac (624749097151625343997167155693306386955406342335438317944743357615371866090815805699001165778460465983112256343358244453803361558681754744674905157342705661162556868715988459643) (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899480510408 : Int) * 176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 ≤ (624749097151477569201802986491280827565103607347043404146718299382017672981175014036863369279741376023766319967309262721272783932520860469040232300743634718867513353993164349317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153418452202123409411385777410837879129373275869097600164439576272617663956945704313951884704420530845999342645924719793510377275512573131643932104814842532841443294626543828992 rfl
  have hInt114 : (624749097151477569201802986491280827565103607347043404146718299382017672981175014036863369279741376023766319967309262721272783932520860469040232300743634718867513353993164349317 : Int) * 1099511627776 < ((3899480510408 : Int)+1) * 176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22738062730318755920013086240993579671760561534860925402751498020114305254774790523570045730373034399974719108854519255147727132483848130544282863675760782358556705373456171007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) + ((q11EdgeS002G034082F03LogK : Rat) * L2.lo))) = N3.frac (3899480510408) 1099511627776 := root129_rdn_cert (3899480510408 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899480510410 : Int)-1) * 176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 < (624749097151625343997167155693306386955406342335438317944743357615371866090815805699001165778460465983112256343358244453803361558681754744674905157342705661162556868715988459643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139742043064804222104996715347728676843079578050873346789708224316075773831642465796890054435455134720571645133129538178543139546435719933944032308449699347286002298905813843967 rfl
  have hInt118 : (624749097151625343997167155693306386955406342335438317944743357615371866090815805699001165778460465983112256343358244453803361558681754744674905157342705661162556868715988459643 : Int) * 1099511627776 ≤ (3899480510410 : Int) * 176156514932442165331398863651831458801133837403958525567191074292731969211720494837521930434793565245974061754779239048658104407996421262188214968490603315200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36414471867637943226402148304102781958054259353085178777482849976656195380078029040631875999338430525402416621649700870114964861560701328244182660040903967913997701094186156032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) + ((q11EdgeS002G034082F03LogUp - q11EdgeS002G034082F03LogDown) / q11EdgeS002G034082F03LogDown)) + ((q11EdgeS002G034082F03LogK : Rat) * L2.hi))) = N3.frac (3899480510410) 1099511627776 := root129_rup_cert (3899480510410 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G034082F03LogPositive.lo = N3.frac (487435063801) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G034082F03LogPositive.hi = N3.frac (1949740255205) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899480510408 : Int) * 137438953472 = (487435063801 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) + ((q11EdgeS002G034082F03LogK : Rat) * L2.lo))) = q11EdgeS002G034082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899480510410 : Int) * 549755813888 = (1949740255205 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082F03LogY * q11EdgeS002G034082F03LogP6) / ((1 : Rat) - (q11EdgeS002G034082F03LogY ^ 2))))) + ((q11EdgeS002G034082F03LogUp - q11EdgeS002G034082F03LogDown) / q11EdgeS002G034082F03LogDown)) + ((q11EdgeS002G034082F03LogK : Rat) * L2.hi))) = q11EdgeS002G034082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G034082F03LogValue : QI := ⟨((487435063801 : Rat) / 137438953472), ((1949740255205 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082F03LogValue_exact : logI q11EdgeS002G034082F03LogArgument = q11EdgeS002G034082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082F03LogArgument q11EdgeS002G034082F03LogK q11EdgeS002G034082F03LogPositive q11EdgeS002G034082F03LogValue q11EdgeS002G034082F03LogK_exact q11EdgeS002G034082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F03LogArgument = N3.frac (3440786082398957970809650032655041651480921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (3440786082398957970809650032655041651480921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3440786082398957970809650032655041651480920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F03LogPositive.lo = N3.frac (487435063801) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G034082F03LogPositive.hi = N3.frac (1949740255205) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G034082F03LogValue.lo = N3.frac (487435063801) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G034082F03LogValue.hi = N3.frac (1949740255205) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (487435063801 : Int) * 137438953472 = (487435063801 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G034082F03LogPositive.lo = q11EdgeS002G034082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1949740255205 : Int) * 549755813888 = (1949740255205 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G034082F03LogPositive.hi = q11EdgeS002G034082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082F03AtanMagnitude : Rat := ((617955051070963400887 : Rat) / 21002846637500000000)
def q11EdgeS002G034082F03AtanReduced : Rat := ((21002846637500000000 : Rat) / 617955051070963400887)
def q11EdgeS002G034082F03AtanRatio : Rat := ((21002846637500000000 : Rat) / 617955051070963400887)
def q11EdgeS002G034082F03AtanDown : Rat := ((4671228525 : Rat) / 137438953472)
def q11EdgeS002G034082F03AtanUp : Rat := ((37369828201 : Rat) / 1099511627776)
def q11EdgeS002G034082F03AtanIndex : Nat := 0
theorem q11EdgeS002G034082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082F03AtanArgument = q11EdgeS002G034082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082F03AtanArgument = N3.frac (617955051070963400887) (21002846637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt5 : (0 : Int) * 21002846637500000000 ≤ (617955051070963400887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617955051070963400887 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082F03AtanMagnitude = N3.frac (617955051070963400887) (21002846637500000000) := rfl
  have hInt8 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (617955051070963400887 : Int) * 21002846637500000000 = (617955051070963400887 : Int) * 21002846637500000000 := rfl
  have hBridge11 : q11EdgeS002G034082F03AtanArgument = q11EdgeS002G034082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082F03AtanMagnitude = q11EdgeS002G034082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G034082F03AtanMagnitude = N3.frac (617955051070963400887) (21002846637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt5 : (1 : Int) * 21002846637500000000 < (617955051070963400887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596952204433463400886 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21002846637500000000 * (617955051070963400887 : Int) = (21002846637500000000 : Int) * 1 * (617955051070963400887 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082F03AtanMagnitude) = N3.frac (21002846637500000000) (617955051070963400887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082F03AtanReduced = N3.frac (21002846637500000000) (617955051070963400887) := rfl
  have hInt14 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21002846637500000000 : Int) * 617955051070963400887 = (21002846637500000000 : Int) * 617955051070963400887 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082F03AtanMagnitude) = q11EdgeS002G034082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082F03AtanIndex_exact : atIdx q11EdgeS002G034082F03AtanReduced = q11EdgeS002G034082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G034082F03AtanReduced = N3.frac (21002846637500000000) (617955051070963400887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (617955051070963400887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617955051070963400886 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21002846637500000000 : Int) * 8 < (1 : Int) * 617955051070963400887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449932277970963400886 rfl
  have hBridge13 : q11EdgeS002G034082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082F03AtanIndex]
theorem q11EdgeS002G034082F03AtanRatio_exact : (q11EdgeS002G034082F03AtanReduced - (q11EdgeS002G034082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082F03AtanReduced * ((q11EdgeS002G034082F03AtanIndex : Rat) / 4)) = q11EdgeS002G034082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G034082F03AtanReduced = N3.frac (21002846637500000000) (617955051070963400887) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21002846637500000000 : Int) * 1 - (0 : Int) * 617955051070963400887) * (617955051070963400887 : Int) = (21002846637500000000 : Int) * 617955051070963400887 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082F03AtanReduced - ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21002846637500000000) (617955051070963400887) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21002846637500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 617955051070963400887 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082F03AtanReduced * ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082F03AtanReduced * ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21002846637500000000 : Int) * 1 * (617955051070963400887 : Int) = (21002846637500000000 : Int) * 617955051070963400887 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F03AtanReduced - ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F03AtanReduced * ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21002846637500000000) (617955051070963400887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082F03AtanRatio = N3.frac (21002846637500000000) (617955051070963400887) := rfl
  have hInt35 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (617955051070963400887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21002846637500000000 : Int) * 617955051070963400887 = (21002846637500000000 : Int) * 617955051070963400887 := rfl
  have hBridge38 : ((q11EdgeS002G034082F03AtanReduced - ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F03AtanReduced * ((q11EdgeS002G034082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082F03AtanDown_exact : rdn q11EdgeS002G034082F03AtanRatio = q11EdgeS002G034082F03AtanDown := by
  have hBridge1 : q11EdgeS002G034082F03AtanRatio = N3.frac (21002846637500000000) (617955051070963400887) := rfl
  have hInt2 : 0 < (617955051070963400887 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37369828200 : Int) * 617955051070963400887 ≤ (21002846637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483184903565082386600 rfl
  have hInt4 : (21002846637500000000 : Int) * 1099511627776 < ((37369828200 : Int)+1) * 617955051070963400887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134770147505881014286 rfl
  have hBridge5 : (rdn q11EdgeS002G034082F03AtanRatio) = N3.frac (37369828200) 1099511627776 := root129_rdn_cert (37369828200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37369828200 : Int) * 137438953472 = (4671228525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082F03AtanRatio) = q11EdgeS002G034082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082F03AtanUp_exact : rup q11EdgeS002G034082F03AtanRatio = q11EdgeS002G034082F03AtanUp := by
  have hBridge1 : q11EdgeS002G034082F03AtanRatio = N3.frac (21002846637500000000) (617955051070963400887) := rfl
  have hInt2 : 0 < (617955051070963400887 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37369828201 : Int)-1) * 617955051070963400887 < (21002846637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483184903565082386599 rfl
  have hInt4 : (21002846637500000000 : Int) * 1099511627776 ≤ (37369828201 : Int) * 617955051070963400887 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134770147505881014287 rfl
  have hBridge5 : (rup q11EdgeS002G034082F03AtanRatio) = N3.frac (37369828201) 1099511627776 := root129_rup_cert (37369828201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F03AtanUp = N3.frac (37369828201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37369828201 : Int) * 1099511627776 = (37369828201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082F03AtanRatio) = q11EdgeS002G034082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082F03AtanH0 : Rat := ((185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273 : Rat) / (77 * 2 ^ 370))
def q11EdgeS002G034082F03AtanH1 : Rat := ((9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997 : Rat) / (231 * 2 ^ 296))
def q11EdgeS002G034082F03AtanH2 : Rat := ((518551140348053039468792416558589853558163080415890964573266482700533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G034082F03AtanH3 : Rat := ((3921408099611902591448783858318776300142217591 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G034082F03AtanH4 : Rat := ((207587741862869426321999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G034082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F03AtanP1 : Rat := ((21820375932773675625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G034082F03AtanP2 : Rat := ((476128805847568654598448688972719140625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G034082F03AtanP3 : Rat := ((10389309536016557182962232230974138454160872526572509765625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G034082F03AtanP4 : Rat := ((226698639757831727057206882526619300012301649062302269445220026538238525390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G034082F03AtanP5 : Rat := ((4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G034082F03AtanP6 : Rat := ((107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G034082F03AtanH6_exact : hsum (-q11EdgeS002G034082F03AtanDown ^ 2) 6 0 = q11EdgeS002G034082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge8 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (-21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082F03AtanH5_exact : hsum (-q11EdgeS002G034082F03AtanDown ^ 2) 5 1 = q11EdgeS002G034082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge8 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (-21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21820375932773675625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH6)) = q11EdgeS002G034082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F03AtanDown ^ 2) 5 0 q11EdgeS002G034082F03AtanH6 q11EdgeS002G034082F03AtanH5 q11EdgeS002G034082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39d192885a634137 : q11EdgeS002G034082F03AtanH4 = N3.frac (207587741862869426321999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanH4_exact : hsum (-q11EdgeS002G034082F03AtanDown ^ 2) 4 2 = q11EdgeS002G034082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge8 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (-21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F03AtanH4 = N3.frac (207587741862869426321999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_39d192885a634137
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21820375932773675625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-21820375932773675625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH5) = N3.frac (-21820375932773675625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-21820375932773675625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207587741862869426321999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH5)) = N3.frac (207587741862869426321999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207587741862869426321999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207587741862869426321999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH5)) = q11EdgeS002G034082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F03AtanDown ^ 2) 4 1 q11EdgeS002G034082F03AtanH5 q11EdgeS002G034082F03AtanH4 q11EdgeS002G034082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a187bf32c88ef94 : q11EdgeS002G034082F03AtanH3 = N3.frac (3921408099611902591448783858318776300142217591) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanH3_exact : hsum (-q11EdgeS002G034082F03AtanDown ^ 2) 3 3 = q11EdgeS002G034082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge8 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (-21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F03AtanH3 = N3.frac (3921408099611902591448783858318776300142217591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4a187bf32c88ef94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F03AtanH4 = N3.frac (207587741862869426321999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_39d192885a634137
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21820375932773675625 : Int) * (207587741862869426321999 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-503293618498154494500365381047903558619375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH4) = N3.frac (-503293618498154494500365381047903558619375) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-503293618498154494500365381047903558619375 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3921408099611902591448783858318776300142217591 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH4)) = N3.frac (3921408099611902591448783858318776300142217591) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3921408099611902591448783858318776300142217591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3921408099611902591448783858318776300142217591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH4)) = q11EdgeS002G034082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F03AtanDown ^ 2) 3 2 q11EdgeS002G034082F03AtanH4 q11EdgeS002G034082F03AtanH3 q11EdgeS002G034082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c278ca3d68cdd10c : q11EdgeS002G034082F03AtanH2 = N3.frac (518551140348053039468792416558589853558163080415890964573266482700533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanH2_exact : hsum (-q11EdgeS002G034082F03AtanDown ^ 2) 2 4 = q11EdgeS002G034082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge8 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (-21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F03AtanH2 = N3.frac (518551140348053039468792416558589853558163080415890964573266482700533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c278ca3d68cdd10c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F03AtanH3 = N3.frac (3921408099611902591448783858318776300142217591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4a187bf32c88ef94
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21820375932773675625 : Int) * (3921408099611902591448783858318776300142217591 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-85566598919355315709524773307607381870389943603011137595602919375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH3) = N3.frac (-85566598919355315709524773307607381870389943603011137595602919375) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-85566598919355315709524773307607381870389943603011137595602919375 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518551140348053039468792416558589853558163080415890964573266482700533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH3)) = N3.frac (518551140348053039468792416558589853558163080415890964573266482700533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518551140348053039468792416558589853558163080415890964573266482700533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518551140348053039468792416558589853558163080415890964573266482700533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH3)) = q11EdgeS002G034082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F03AtanDown ^ 2) 2 3 q11EdgeS002G034082F03AtanH3 q11EdgeS002G034082F03AtanH2 q11EdgeS002G034082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f8034a40313cbf3 : q11EdgeS002G034082F03AtanH1 = N3.frac (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanH1_exact : hsum (-q11EdgeS002G034082F03AtanDown ^ 2) 1 5 = q11EdgeS002G034082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge8 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (-21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F03AtanH1 = N3.frac (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9f8034a40313cbf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F03AtanH2 = N3.frac (518551140348053039468792416558589853558163080415890964573266482700533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c278ca3d68cdd10c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21820375932773675625 : Int) * (518551140348053039468792416558589853558163080415890964573266482700533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-2262996164552600204617505352844667989863234719221631609760691662337815888213328511321625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH2) = N3.frac (-2262996164552600204617505352844667989863234719221631609760691662337815888213328511321625) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-2262996164552600204617505352844667989863234719221631609760691662337815888213328511321625 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH2)) = N3.frac (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH2)) = q11EdgeS002G034082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F03AtanDown ^ 2) 1 4 q11EdgeS002G034082F03AtanH2 q11EdgeS002G034082F03AtanH1 q11EdgeS002G034082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_65e254897273f9bf : q11EdgeS002G034082F03AtanH0 = N3.frac (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanH0_exact : hsum (-q11EdgeS002G034082F03AtanDown ^ 2) 0 6 = q11EdgeS002G034082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge8 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (-21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F03AtanH0 = N3.frac (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_65e254897273f9bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F03AtanH1 = N3.frac (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9f8034a40313cbf3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21820375932773675625 : Int) * (9796446647616056489553042359411598396090601940359653311357143837530946557446417912973634997 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-71254049552114252061423040733757197113924805497386890850611830383056647474666242114179177140640921622941949375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH1) = N3.frac (-71254049552114252061423040733757197113924805497386890850611830383056647474666242114179177140640921622941949375) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-71254049552114252061423040733757197113924805497386890850611830383056647474666242114179177140640921622941949375 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH1)) = N3.frac (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F03AtanDown ^ 2)) * q11EdgeS002G034082F03AtanH1)) = q11EdgeS002G034082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F03AtanDown ^ 2) 0 5 q11EdgeS002G034082F03AtanH1 q11EdgeS002G034082F03AtanH0 q11EdgeS002G034082F03AtanH1_exact hBridge33
theorem q11EdgeS002G034082F03AtanP0_exact : (q11EdgeS002G034082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a078ecdc2f4f8b4 : q11EdgeS002G034082F03AtanP1 = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanP1_exact : (q11EdgeS002G034082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G034082F03AtanP1 = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4a078ecdc2f4f8b4
  have hBridge2 : q11EdgeS002G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge10 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21820375932773675625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03AtanP0 * (q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21820375932773675625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (21820375932773675625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F03AtanP0 * (q11EdgeS002G034082F03AtanDown ^ 2)) = q11EdgeS002G034082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03AtanDown ^ 2) 0 q11EdgeS002G034082F03AtanP0 q11EdgeS002G034082F03AtanP1 q11EdgeS002G034082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6cc509792b75e727 : q11EdgeS002G034082F03AtanP2 = N3.frac (476128805847568654598448688972719140625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanP2_exact : (q11EdgeS002G034082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G034082F03AtanP2 = N3.frac (476128805847568654598448688972719140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6cc509792b75e727
  have hBridge2 : q11EdgeS002G034082F03AtanP1 = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4a078ecdc2f4f8b4
  have hBridge3 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge10 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21820375932773675625 : Int) * (21820375932773675625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (476128805847568654598448688972719140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03AtanP1 * (q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (476128805847568654598448688972719140625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476128805847568654598448688972719140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (476128805847568654598448688972719140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F03AtanP1 * (q11EdgeS002G034082F03AtanDown ^ 2)) = q11EdgeS002G034082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03AtanDown ^ 2) 1 q11EdgeS002G034082F03AtanP1 q11EdgeS002G034082F03AtanP2 q11EdgeS002G034082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_199bdb35ccc7339f : q11EdgeS002G034082F03AtanP3 = N3.frac (10389309536016557182962232230974138454160872526572509765625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanP3_exact : (q11EdgeS002G034082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G034082F03AtanP3 = N3.frac (10389309536016557182962232230974138454160872526572509765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_199bdb35ccc7339f
  have hBridge2 : q11EdgeS002G034082F03AtanP2 = N3.frac (476128805847568654598448688972719140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6cc509792b75e727
  have hBridge3 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge10 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476128805847568654598448688972719140625 : Int) * (21820375932773675625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (10389309536016557182962232230974138454160872526572509765625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03AtanP2 * (q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (10389309536016557182962232230974138454160872526572509765625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10389309536016557182962232230974138454160872526572509765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (10389309536016557182962232230974138454160872526572509765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F03AtanP2 * (q11EdgeS002G034082F03AtanDown ^ 2)) = q11EdgeS002G034082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03AtanDown ^ 2) 2 q11EdgeS002G034082F03AtanP2 q11EdgeS002G034082F03AtanP3 q11EdgeS002G034082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_830bf5a1470afca2 : q11EdgeS002G034082F03AtanP4 = N3.frac (226698639757831727057206882526619300012301649062302269445220026538238525390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanP4_exact : (q11EdgeS002G034082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G034082F03AtanP4 = N3.frac (226698639757831727057206882526619300012301649062302269445220026538238525390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_830bf5a1470afca2
  have hBridge2 : q11EdgeS002G034082F03AtanP3 = N3.frac (10389309536016557182962232230974138454160872526572509765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_199bdb35ccc7339f
  have hBridge3 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge10 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10389309536016557182962232230974138454160872526572509765625 : Int) * (21820375932773675625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (226698639757831727057206882526619300012301649062302269445220026538238525390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03AtanP3 * (q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (226698639757831727057206882526619300012301649062302269445220026538238525390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226698639757831727057206882526619300012301649062302269445220026538238525390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (226698639757831727057206882526619300012301649062302269445220026538238525390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F03AtanP3 * (q11EdgeS002G034082F03AtanDown ^ 2)) = q11EdgeS002G034082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03AtanDown ^ 2) 3 q11EdgeS002G034082F03AtanP3 q11EdgeS002G034082F03AtanP4 q11EdgeS002G034082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6777660b4f006b6f : q11EdgeS002G034082F03AtanP5 = N3.frac (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanP5_exact : (q11EdgeS002G034082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G034082F03AtanP5 = N3.frac (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6777660b4f006b6f
  have hBridge2 : q11EdgeS002G034082F03AtanP4 = N3.frac (226698639757831727057206882526619300012301649062302269445220026538238525390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_830bf5a1470afca2
  have hBridge3 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge10 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226698639757831727057206882526619300012301649062302269445220026538238525390625 : Int) * (21820375932773675625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03AtanP4 * (q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F03AtanP4 * (q11EdgeS002G034082F03AtanDown ^ 2)) = q11EdgeS002G034082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03AtanDown ^ 2) 4 q11EdgeS002G034082F03AtanP4 q11EdgeS002G034082F03AtanP5 q11EdgeS002G034082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4fe07fc8f6326c9 : q11EdgeS002G034082F03AtanP6 = N3.frac (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanP6_exact : (q11EdgeS002G034082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G034082F03AtanP6 = N3.frac (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a4fe07fc8f6326c9
  have hBridge2 : q11EdgeS002G034082F03AtanP5 = N3.frac (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6777660b4f006b6f
  have hBridge3 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671228525 : Int) * (4671228525 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21820375932773675625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F03AtanDown ^ 2) = (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanDown) := pow_two q11EdgeS002G034082F03AtanDown
  have hBridge10 : (q11EdgeS002G034082F03AtanDown ^ 2) = N3.frac (21820375932773675625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4946649542964320937386360556704409068908197973197050794738265431771330204403252925968170166015625 : Int) * (21820375932773675625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F03AtanP5 * (q11EdgeS002G034082F03AtanDown ^ 2)) = N3.frac (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F03AtanP5 * (q11EdgeS002G034082F03AtanDown ^ 2)) = q11EdgeS002G034082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F03AtanDown ^ 2) 5 q11EdgeS002G034082F03AtanP5 q11EdgeS002G034082F03AtanP6 q11EdgeS002G034082F03AtanP5_exact hBridge19
def q11EdgeS002G034082F03AtanSeries : QI := ⟨((212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Rat) / (1001 * 2 ^ 481)), ((212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G034082F03AtanShifted : QI := ⟨((212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Rat) / (1001 * 2 ^ 481)), ((212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G034082F03AtanPositive : QI := ⟨((915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071 : Rat) / (95462799072265625 * 2 ^ 481)), ((915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G034082F03AtanValue : QI := ⟨((1689753377403 : Rat) / 1099511627776), ((1689753377405 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d88d32517a4e4631 : q11EdgeS002G034082F03AtanSeries.lo = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_542cc678a736fd36 : q11EdgeS002G034082F03AtanSeries.hi = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanSeries_exact : atser q11EdgeS002G034082F03AtanRatio = q11EdgeS002G034082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082F03AtanRatio q11EdgeS002G034082F03AtanDown q11EdgeS002G034082F03AtanUp q11EdgeS002G034082F03AtanH0 q11EdgeS002G034082F03AtanP6 q11EdgeS002G034082F03AtanSeries
    q11EdgeS002G034082F03AtanDown_exact q11EdgeS002G034082F03AtanUp_exact q11EdgeS002G034082F03AtanH0_exact q11EdgeS002G034082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F03AtanDown = N3.frac (4671228525) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G034082F03AtanUp = N3.frac (37369828201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082F03AtanH0 = N3.frac (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_65e254897273f9bf
  have hBridge7 : q11EdgeS002G034082F03AtanP6 = N3.frac (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a4fe07fc8f6326c9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4671228525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4671228525 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (4671228525 : Int) * (185106631516999088100568343054911888737403892810825818274677866692988560564761980308111559447501601775039067038273 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (864675377308870162734362912790090056031787298543971991131141536082435581608806272250739005373402722194753122938568104337325 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanH0) = N3.frac (864675377308870162734362912790090056031787298543971991131141536082435581608806272250739005373402722194753122938568104337325) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4671228525 : Int) * (107937752635164570693677906230519987255670604198483326389425280788626595939126959321277502548139290869235992431640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (504201909033774660693687272746280190051324994335940075967168629975967050524499015978066109343628441181647212803363800048828125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanP6) = N3.frac (504201909033774660693687272746280190051324994335940075967168629975967050524499015978066109343628441181647212803363800048828125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (504201909033774660693687272746280190051324994335940075967168629975967050524499015978066109343628441181647212803363800048828125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (504201909033774660693687272746280190051324994335940075967168629975967050524499015978066109343628441181647212803363800048828125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanP6) / (13 : Rat)) = N3.frac (504201909033774660693687272746280190051324994335940075967168629975967050524499015978066109343628441181647212803363800048828125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((864675377308870162734362912790090056031787298543971991131141536082435581608806272250739005373402722194753122938568104337325 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (504201909033774660693687272746280190051324994335940075967168629975967050524499015978066109343628441181647212803363800048828125 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanH0) - ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanP6) / (13 : Rat))) = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((864675377308870162734362912790090056031787298543971991131141536082435581608806272250739005373402722194753122938568104337325 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (504201909033774660693687272746280190051324994335940075967168629975967050524499015978066109343628441181647212803363800048828125 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (212332329059035776334155847970265841967185915466907483313882971234092899875334540139876712644627791544011706605136855232673150031960309056647932025 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanH0) + ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanP6) / (13 : Rat))) = N3.frac (212332329059035776334155847970265841967185915466907483313882971234092899875334540139876712644627791544011706605136855232673150031960309056647932025) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37369828201 : Int) * 137438953472 - (4671228525 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G034082F03AtanUp - q11EdgeS002G034082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((212332329059035776334155847970265841967185915466907483313882971234092899875334540139876712644627791544011706605136855232673150031960309056647932025 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanH0) + ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F03AtanUp - q11EdgeS002G034082F03AtanDown)) = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082F03AtanSeries.lo = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d88d32517a4e4631
  have hBridge52 : q11EdgeS002G034082F03AtanSeries.hi = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_542cc678a736fd36
  have hInt53 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanH0) - ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanP6) / (13 : Rat))) = q11EdgeS002G034082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanH0) + ((q11EdgeS002G034082F03AtanDown * q11EdgeS002G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F03AtanUp - q11EdgeS002G034082F03AtanDown)) = q11EdgeS002G034082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_361cf333528dd959 : q11EdgeS002G034082F03AtanShifted.lo = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aef063c0d1a7fe5b : q11EdgeS002G034082F03AtanShifted.hi = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanShifted_exact : atanS q11EdgeS002G034082F03AtanReduced = q11EdgeS002G034082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082F03AtanReduced q11EdgeS002G034082F03AtanRatio q11EdgeS002G034082F03AtanIndex q11EdgeS002G034082F03AtanSeries q11EdgeS002G034082F03AtanShifted
    q11EdgeS002G034082F03AtanIndex_exact q11EdgeS002G034082F03AtanRatio_exact q11EdgeS002G034082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F03AtanSeries.lo = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d88d32517a4e4631
  have hBridge5 : q11EdgeS002G034082F03AtanSeries.hi = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_542cc678a736fd36
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082F03AtanSeries.lo) = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082F03AtanSeries.hi) = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082F03AtanShifted.lo = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_361cf333528dd959
  have hBridge17 : q11EdgeS002G034082F03AtanShifted.hi = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aef063c0d1a7fe5b
  have hInt18 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082F03AtanSeries.lo) = q11EdgeS002G034082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082F03AtanSeries.hi) = q11EdgeS002G034082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5f4c44793eb9e0d4 : q11EdgeS002G034082F03AtanPositive.lo = N3.frac (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb6a03dba1bba7c9 : q11EdgeS002G034082F03AtanPositive.hi = N3.frac (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F03AtanPositive_exact : atanP q11EdgeS002G034082F03AtanMagnitude = q11EdgeS002G034082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082F03AtanMagnitude q11EdgeS002G034082F03AtanReduced q11EdgeS002G034082F03AtanShifted q11EdgeS002G034082F03AtanPositive
    q11EdgeS002G034082F03AtanReduced_exact q11EdgeS002G034082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F03AtanMagnitude = N3.frac (617955051070963400887) (21002846637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt7 : (1 : Int) * 21002846637500000000 < (617955051070963400887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596952204433463400886 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082F03AtanShifted.lo = N3.frac (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_361cf333528dd959
  have hBridge24 : q11EdgeS002G034082F03AtanShifted.hi = N3.frac (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aef063c0d1a7fe5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (212332329064719882295248836231514850808560075926969944267383013252387991198614383322701019841889644995296685738936255889922153501581153870946707577 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071 : Int) * 100000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F03AtanShifted.hi) = N3.frac (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (212332329059035776256508753979064544220358075463980334045978922106358128176390571123577786863854943083389525766218075290699479260242283849128400775 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297 : Int) * 200000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F03AtanShifted.lo) = N3.frac (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082F03AtanPositive.lo = N3.frac (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f4c44793eb9e0d4
  have hBridge46 : q11EdgeS002G034082F03AtanPositive.hi = N3.frac (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb6a03dba1bba7c9
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F03AtanShifted.hi) = q11EdgeS002G034082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F03AtanShifted.lo) = q11EdgeS002G034082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082F03AtanValue_exact : atanI q11EdgeS002G034082F03AtanArgument = q11EdgeS002G034082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082F03AtanArgument q11EdgeS002G034082F03AtanMagnitude q11EdgeS002G034082F03AtanPositive q11EdgeS002G034082F03AtanValue
    q11EdgeS002G034082F03AtanMagnitude_exact q11EdgeS002G034082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F03AtanArgument = N3.frac (617955051070963400887) (21002846637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt7 : (0 : Int) * 21002846637500000000 ≤ (617955051070963400887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617955051070963400887 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F03AtanPositive.lo = N3.frac (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f4c44793eb9e0d4
  have hBridge10 : q11EdgeS002G034082F03AtanPositive.hi = N3.frac (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb6a03dba1bba7c9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689753377403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127235028601993594604679802358511382566250165130638226804748721989486152711296873742396452268332709442758207682571821832815296654712928066407828599329765873156096 rfl
  have hInt13 : (915979122664891780431422668073425399111882962179666520721185412914294573909370856502407482766648030099647089588394565670838324003532183083491961288181367698234071 : Int) * 1099511627776 < ((1689753377403 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 468786680623910531298064267126763785290795340547087779132830645950462331816021200625208072185127118577525826674981284383299400545102359254987371400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G034082F03AtanPositive.lo) = N3.frac (1689753377403) 1099511627776 := root129_rdn_cert (1689753377403 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689753377405 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127235040020545516000507012859489184981610763573672536710218173161447937698993043893442716451022461395998128634107772957002927734939401868839107045711621990121471 rfl
  have hInt17 : (915979122665433859028490385171767664128851859878375932813580008876256913715195515217176198060877590548227967280081552139204235661043336334853974250384362591872297 : Int) * 1099511627776 ≤ (1689753377405 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 468786669205358609902237056625785982875434742104053469227361194778500546828325030474161808002437366624285905723445333259111769464875885452556092954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G034082F03AtanPositive.hi) = N3.frac (1689753377405) 1099511627776 := root129_rup_cert (1689753377405 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082F03AtanValue.lo = N3.frac (1689753377403) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082F03AtanValue.hi = N3.frac (1689753377405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689753377403 : Int) * 1099511627776 = (1689753377403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082F03AtanPositive.lo) = q11EdgeS002G034082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689753377405 : Int) * 1099511627776 = (1689753377405 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082F03AtanPositive.hi) = q11EdgeS002G034082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082F03 : EV := ⟨⟨((667893568549 : Rat) / 137438953472), ((5343148548399 : Rat) / 1099511627776)⟩, ⟨((487435063801 : Rat) / 274877906944), ((1949740255205 : Rat) / 1099511627776)⟩, ⟨((1689753377403 : Rat) / 1099511627776), ((1689753377405 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082F03AtU_exact : edge q11EdgeS002G034082F03U q11EdgeS002G034082Y = q11EdgeS002G034082F03 := by
  refine q11Edge082_exact q11EdgeS002G034082F03U q11EdgeS002G034082Y q11EdgeS002G034082F03LogArgument q11EdgeS002G034082F03AtanArgument q11EdgeS002G034082F03LogValue q11EdgeS002G034082F03AtanValue q11EdgeS002G034082F03
    q11EdgeS002G034082F03LogArgument_exact q11EdgeS002G034082F03AtanArgument_exact q11EdgeS002G034082F03LogValue_exact q11EdgeS002G034082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F03U = N3.frac (1853865153212890202661) (314922578426440445000) := rfl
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
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (1853865153212890202661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1853865153212890202661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082F03LogValue.lo = N3.frac (487435063801) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G034082F03LogValue.hi = N3.frac (1949740255205) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (487435063801 : Int) * (274877906944 : Int) = (487435063801 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.lo) = N3.frac (487435063801) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1949740255205 : Int) * (1099511627776 : Int) = (1949740255205 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.hi) = N3.frac (1949740255205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082F03AtanValue.lo = N3.frac (1689753377403) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082F03AtanValue.hi = N3.frac (1689753377405) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((487435063801 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212557156857 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.lo) - (1 : Rat)) = N3.frac (212557156857) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1853865153212890202661 : Int) * (212557156857 : Int) * (86565259207267638589867950080000 : Int) = (394052306163198640321332695796477 : Int) * 314922578426440445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.lo) - (1 : Rat))) = N3.frac (394052306163198640321332695796477) (86565259207267638589867950080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1689753377403 : Int) * (2164131480181690964746698752 : Int) = (665430582014866256857734375 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.lo) = N3.frac (665430582014866256857734375) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86565259207267638589867950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((394052306163198640321332695796477 : Int) * 2164131480181690964746698752 + (665430582014866256857734375 : Int) * 86565259207267638589867950080000) * (86565259207267638589867950080000 : Int) = (420669529443793290595642070796477 : Int) * 86565259207267638589867950080000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.lo)) = N3.frac (420669529443793290595642070796477) (86565259207267638589867950080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1949740255205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850228627429 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.hi) - (1 : Rat)) = N3.frac (850228627429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1853865153212890202661 : Int) * (850228627429 : Int) * (346261036829070554359471800320000 : Int) = (1576209224654648426438543673388569 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.hi) - (1 : Rat))) = N3.frac (1576209224654648426438543673388569) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1689753377405 : Int) * (2164131480181690964746698752 : Int) = (665430582015653863606640625 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.hi) = N3.frac (665430582015653863606640625) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1576209224654648426438543673388569 : Int) * 2164131480181690964746698752 + (665430582015653863606640625 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (1682678117777153044615606173388569 : Int) * 346261036829070554359471800320000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.hi)) = N3.frac (1682678117777153044615606173388569) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86565259207267638589867950080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5343148548392 : Int) * 86565259207267638589867950080000 ≤ (420669529443793290595642070796477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19825054791186564385138804785152 rfl
  have hInt80 : (420669529443793290595642070796477 : Int) * 1099511627776 < ((5343148548392 : Int)+1) * 86565259207267638589867950080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66740204416081074204729145294847 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.lo))) = N3.frac (5343148548392) 1099511627776 := root129_rdn_cert (5343148548392 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5343148548399 : Int)-1) * 346261036829070554359471800320000 < (1682678117777153044615606173388569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178637535042595353596283053932543 rfl
  have hInt84 : (1682678117777153044615606173388569 : Int) * 1099511627776 ≤ (5343148548399 : Int) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167623501786475200763188746387456 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.hi))) = N3.frac (5343148548399) 1099511627776 := root129_rup_cert (5343148548399 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082F03.g.lo = N3.frac (667893568549) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5343148548392 : Int) * 137438953472 = (667893568549 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.lo))) = q11EdgeS002G034082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082F03.g.hi = N3.frac (5343148548399) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5343148548399 : Int) * 1099511627776 = (5343148548399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F03AtanValue.hi))) = q11EdgeS002G034082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082F03.l.lo = N3.frac (487435063801) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (487435063801 : Int) * 274877906944 = (487435063801 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.lo) = q11EdgeS002G034082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082F03.l.hi = N3.frac (1949740255205) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1949740255205 : Int) * 1099511627776 = (1949740255205 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F03LogValue.hi) = q11EdgeS002G034082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082F03.a.lo = N3.frac (1689753377403) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689753377403 : Int) * 1099511627776 = (1689753377403 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082F03AtanValue.lo = q11EdgeS002G034082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082F03.a.hi = N3.frac (1689753377405) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689753377405 : Int) * 1099511627776 = (1689753377405 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082F03AtanValue.hi = q11EdgeS002G034082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082F03_exact : edge (q11EdgeS002G034082X + frequencyEdge 3) q11EdgeS002G034082Y = q11EdgeS002G034082F03 := by
  rw [q11EdgeS002G034082F03U_exact]
  exact q11EdgeS002G034082F03AtU_exact

end Li2Lean.P0.Q11Data
end
