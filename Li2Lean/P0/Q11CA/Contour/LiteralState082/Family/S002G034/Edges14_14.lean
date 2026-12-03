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
def q11EdgeS002G034082E0U : Rat := ((751636128720348645161 : Rat) / 314922578426440445000)
def q11EdgeS002G034082E0LogArgument : Rat := ((568926946099617622944278373801288288715921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082E0AtanArgument : Rat := ((751636128720348645161 : Rat) / 63008539912500000000)
theorem q11EdgeS002G034082E0U_exact : q11EdgeS002G034082X = q11EdgeS002G034082E0U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082E0U = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751636128720348645161 : Int) * 314922578426440445000 = (751636128720348645161 : Int) * 314922578426440445000 := rfl
  have hBridge6 : q11EdgeS002G034082X = q11EdgeS002G034082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G034082E0LogArgument_exact : q11EdgeS002G034082E0U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082E0LogArgument := by
  have hBridge1 : q11EdgeS002G034082E0U = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751636128720348645161 : Int) * (751636128720348645161 : Int) * (99176230402757532787585873131798025000000 : Int) = (564956869997712517436622123801288288715921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082E0U * q11EdgeS002G034082E0U) = N3.frac (564956869997712517436622123801288288715921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0U ^ 2) = (q11EdgeS002G034082E0U * q11EdgeS002G034082E0U) := pow_two q11EdgeS002G034082E0U
  have hBridge8 : (q11EdgeS002G034082E0U ^ 2) = N3.frac (564956869997712517436622123801288288715921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((564956869997712517436622123801288288715921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (568926946099617622944278373801288288715921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082E0U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (568926946099617622944278373801288288715921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082E0LogArgument = N3.frac (568926946099617622944278373801288288715921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (568926946099617622944278373801288288715921 : Int) * 99176230402757532787585873131798025000000 = (568926946099617622944278373801288288715921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082E0U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082E0AtanArgument_exact : q11EdgeS002G034082E0U / q11EdgeS002G034082Y = q11EdgeS002G034082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G034082E0U = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751636128720348645161 : Int) * 62984515685288089 * (63008539912500000000 : Int) = (751636128720348645161 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082E0U / q11EdgeS002G034082Y) = N3.frac (751636128720348645161) (63008539912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082E0AtanArgument = N3.frac (751636128720348645161) (63008539912500000000) := rfl
  have hInt10 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751636128720348645161 : Int) * 63008539912500000000 = (751636128720348645161 : Int) * 63008539912500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082E0U / q11EdgeS002G034082Y) = q11EdgeS002G034082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082E0LogK : Int := 3
def q11EdgeS002G034082E0LogDown : Rat := ((788422021651 : Rat) / 1099511627776)
def q11EdgeS002G034082E0LogUp : Rat := ((197105505413 : Rat) / 274877906944)
def q11EdgeS002G034082E0LogY : Rat := ((-311089606125 : Rat) / 1887933649427)
theorem q11EdgeS002G034082E0LogK_exact : logRed q11EdgeS002G034082E0LogArgument = q11EdgeS002G034082E0LogK := by
  have hBridge1 : q11EdgeS002G034082E0LogArgument = N3.frac (568926946099617622944278373801288288715921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23896909234081378316935751125204220197519 : Int) * 568926946099617622944278373801288288715921 + (137085222301286962200873717414973796397020 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082E0LogArgument.num = (568926946099617622944278373801288288715921 : Int) ∧ q11EdgeS002G034082E0LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (-23896909234081378316935751125204220197519) (137085222301286962200873717414973796397020) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 568926946099617622944278373801288288715921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (568926946099617622944278373801288288715921 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 568926946099617622944278373801288288715921 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (568926946099617622944278373801288288715921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (568926946099617622944278373801288288715921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082E0LogArgument / pow2z (2 : Int)) = N3.frac (568926946099617622944278373801288288715921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (396704921611030131150343492527192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396704921611030131150343492527192099999999 rfl
  have hInt41 : (4 : Int) * 396704921611030131150343492527192100000000 < (568926946099617622944278373801288288715921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119961151854732344231461151295096466147762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G034082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G034082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 568926946099617622944278373801288288715921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G034082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G034082E0LogDown_exact : rdn (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK) = q11EdgeS002G034082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogArgument = N3.frac (568926946099617622944278373801288288715921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793409843222060262300686985054384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568926946099617622944278373801288288715921 : Int) * 1 * (793409843222060262300686985054384200000000 : Int) = (568926946099617622944278373801288288715921 : Int) * 99176230402757532787585873131798025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK) = N3.frac (568926946099617622944278373801288288715921) (793409843222060262300686985054384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793409843222060262300686985054384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788422021651 : Int) * 793409843222060262300686985054384200000000 ≤ (568926946099617622944278373801288288715921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679475130180347321207065947015437357021696 rfl
  have hInt18 : (568926946099617622944278373801288288715921 : Int) * 1099511627776 < ((788422021651 : Int)+1) * 793409843222060262300686985054384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113934713041712941093621038038946842978303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK)) = N3.frac (788422021651) 1099511627776 := root129_rdn_cert (788422021651 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082E0LogDown = N3.frac (788422021651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788422021651 : Int) * 1099511627776 = (788422021651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK)) = q11EdgeS002G034082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082E0LogUp_exact : rup (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK) = q11EdgeS002G034082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogArgument = N3.frac (568926946099617622944278373801288288715921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793409843222060262300686985054384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568926946099617622944278373801288288715921 : Int) * 1 * (793409843222060262300686985054384200000000 : Int) = (568926946099617622944278373801288288715921 : Int) * 99176230402757532787585873131798025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK) = N3.frac (568926946099617622944278373801288288715921) (793409843222060262300686985054384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793409843222060262300686985054384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788422021652 : Int)-1) * 793409843222060262300686985054384200000000 < (568926946099617622944278373801288288715921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679475130180347321207065947015437357021695 rfl
  have hInt18 : (568926946099617622944278373801288288715921 : Int) * 1099511627776 ≤ (788422021652 : Int) * 793409843222060262300686985054384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113934713041712941093621038038946842978304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK)) = N3.frac (788422021652) 1099511627776 := root129_rup_cert (788422021652 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082E0LogUp = N3.frac (197105505413) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788422021652 : Int) * 274877906944 = (197105505413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082E0LogArgument / pow2z q11EdgeS002G034082E0LogK)) = q11EdgeS002G034082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082E0LogY_exact : logCoordinate q11EdgeS002G034082E0LogDown = q11EdgeS002G034082E0LogY := by
  have hBridge1 : q11EdgeS002G034082E0LogDown = N3.frac (788422021651) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788422021651 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-311089606125 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082E0LogDown - (1 : Rat)) = N3.frac (-311089606125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788422021651 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1887933649427 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082E0LogDown + (1 : Rat)) = N3.frac (1887933649427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-311089606125 : Int) * 1099511627776 * (1887933649427 : Int) = (-311089606125 : Int) * 1099511627776 * (1887933649427 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082E0LogDown - (1 : Rat)) / (q11EdgeS002G034082E0LogDown + (1 : Rat))) = N3.frac (-311089606125) (1887933649427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082E0LogDown = ((q11EdgeS002G034082E0LogDown - (1 : Rat)) / (q11EdgeS002G034082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082E0LogDown = N3.frac (-311089606125) (1887933649427) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt23 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-311089606125 : Int) * 1887933649427 = (-311089606125 : Int) * 1887933649427 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082E0LogDown = q11EdgeS002G034082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082E0LogH0 : Rat := ((6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764 : Rat) / 6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139)
def q11EdgeS002G034082E0LogH1 : Rat := ((1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891 : Rat) / 5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673)
def q11EdgeS002G034082E0LogH2 : Rat := ((507964648403498759416093361500737238880075161371325472061058118273651686304 : Rat) / 2490479965208308342870080404739996707599992095414497760469029367113183040895)
def q11EdgeS002G034082E0LogH3 : Rat := ((20394683788561366814601941430729755778318097034593 : Rat) / 139746066922731588305498194048831202393796929054651)
def q11EdgeS002G034082E0LogH4 : Rat := ((40078218798377324649352244 : Rat) / 352865052999236303205404571)
def q11EdgeS002G034082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082E0LogP1 : Rat := ((96776743039007637515625 : Rat) / 3564293464638750537428329)
def q11EdgeS002G034082E0LogP2 : Rat := ((9365737993238113223295194003300394922119140625 : Rat) / 12704187902066508027772563095348291126708811732241)
def q11EdgeS002G034082E0LogP3 : Rat := ((906385619142275933922290031135144473463332102676917214969635009765625 : Rat) / 45281453912878333506728734631636303774545310825718141099436897583876055289)
def q11EdgeS002G034082E0LogP4 : Rat := ((87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625 : Rat) / 161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081)
def q11EdgeS002G034082E0LogP5 : Rat := ((8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625 : Rat) / 575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649)
def q11EdgeS002G034082E0LogP6 : Rat := ((821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625 : Rat) / 2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521)
theorem q11EdgeS002G034082E0LogH6_exact : hsum (q11EdgeS002G034082E0LogY ^ 2) 6 0 = q11EdgeS002G034082E0LogH6 := by
  have hBridge1 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt2 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge6 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge8 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082E0LogH5_exact : hsum (q11EdgeS002G034082E0LogY ^ 2) 5 1 = q11EdgeS002G034082E0LogH5 := by
  have hBridge1 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt2 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge6 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge8 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96776743039007637515625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3564293464638750537428329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH6)) = q11EdgeS002G034082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 5 0 q11EdgeS002G034082E0LogH6 q11EdgeS002G034082E0LogH5 q11EdgeS002G034082E0LogH6_exact hBridge32
theorem q11EdgeS002G034082E0LogH4_exact : hsum (q11EdgeS002G034082E0LogY ^ 2) 4 2 = q11EdgeS002G034082E0LogH4 := by
  have hBridge1 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt2 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge6 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge8 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogH4 = N3.frac (40078218798377324649352244) (352865052999236303205404571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39207228111026255911711619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96776743039007637515625 : Int) * (1 : Int) * (39207228111026255911711619 : Int) = (96776743039007637515625 : Int) * 3564293464638750537428329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH5) = N3.frac (96776743039007637515625) (39207228111026255911711619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39207228111026255911711619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352865052999236303205404571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39207228111026255911711619 + (96776743039007637515625 : Int) * 9) * (352865052999236303205404571 : Int) = (40078218798377324649352244 : Int) * 9 * 39207228111026255911711619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH5)) = N3.frac (40078218798377324649352244) (352865052999236303205404571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352865052999236303205404571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352865052999236303205404571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40078218798377324649352244 : Int) * 352865052999236303205404571 = (40078218798377324649352244 : Int) * 352865052999236303205404571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH5)) = q11EdgeS002G034082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 4 1 q11EdgeS002G034082E0LogH5 q11EdgeS002G034082E0LogH4 q11EdgeS002G034082E0LogH5_exact hBridge32
theorem q11EdgeS002G034082E0LogH3_exact : hsum (q11EdgeS002G034082E0LogY ^ 2) 3 3 = q11EdgeS002G034082E0LogH3 := by
  have hBridge1 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt2 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge6 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge8 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogH3 = N3.frac (20394683788561366814601941430729755778318097034593) (139746066922731588305498194048831202393796929054651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E0LogH4 = N3.frac (40078218798377324649352244) (352865052999236303205404571) := rfl
  have hInt19 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352865052999236303205404571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139746066922731588305498194048831202393796929054651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96776743039007637515625 : Int) * (40078218798377324649352244 : Int) * (139746066922731588305498194048831202393796929054651 : Int) = (430959942456854199530770852325298293489964312500 : Int) * 3564293464638750537428329 * 352865052999236303205404571 := rfl
  have hBridge23 : ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH4) = N3.frac (430959942456854199530770852325298293489964312500) (139746066922731588305498194048831202393796929054651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139746066922731588305498194048831202393796929054651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139746066922731588305498194048831202393796929054651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139746066922731588305498194048831202393796929054651 + (430959942456854199530770852325298293489964312500 : Int) * 7) * (139746066922731588305498194048831202393796929054651 : Int) = (20394683788561366814601941430729755778318097034593 : Int) * 7 * 139746066922731588305498194048831202393796929054651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH4)) = N3.frac (20394683788561366814601941430729755778318097034593) (139746066922731588305498194048831202393796929054651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139746066922731588305498194048831202393796929054651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139746066922731588305498194048831202393796929054651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20394683788561366814601941430729755778318097034593 : Int) * 139746066922731588305498194048831202393796929054651 = (20394683788561366814601941430729755778318097034593 : Int) * 139746066922731588305498194048831202393796929054651 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH4)) = q11EdgeS002G034082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 3 2 q11EdgeS002G034082E0LogH4 q11EdgeS002G034082E0LogH3 q11EdgeS002G034082E0LogH4_exact hBridge32
theorem q11EdgeS002G034082E0LogH2_exact : hsum (q11EdgeS002G034082E0LogY ^ 2) 2 4 = q11EdgeS002G034082E0LogH2 := by
  have hBridge1 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt2 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge6 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge8 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogH2 = N3.frac (507964648403498759416093361500737238880075161371325472061058118273651686304) (2490479965208308342870080404739996707599992095414497760469029367113183040895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E0LogH3 = N3.frac (20394683788561366814601941430729755778318097034593) (139746066922731588305498194048831202393796929054651) := rfl
  have hInt19 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139746066922731588305498194048831202393796929054651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (498095993041661668574016080947999341519998419082899552093805873422636608179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96776743039007637515625 : Int) * (20394683788561366814601941430729755778318097034593 : Int) * (498095993041661668574016080947999341519998419082899552093805873422636608179 : Int) = (1973731072367418168415456110547579472015348457685183993450448970203015625 : Int) * 3564293464638750537428329 * 139746066922731588305498194048831202393796929054651 := rfl
  have hBridge23 : ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH3) = N3.frac (1973731072367418168415456110547579472015348457685183993450448970203015625) (498095993041661668574016080947999341519998419082899552093805873422636608179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (498095993041661668574016080947999341519998419082899552093805873422636608179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2490479965208308342870080404739996707599992095414497760469029367113183040895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 498095993041661668574016080947999341519998419082899552093805873422636608179 + (1973731072367418168415456110547579472015348457685183993450448970203015625 : Int) * 5) * (2490479965208308342870080404739996707599992095414497760469029367113183040895 : Int) = (507964648403498759416093361500737238880075161371325472061058118273651686304 : Int) * 5 * 498095993041661668574016080947999341519998419082899552093805873422636608179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH3)) = N3.frac (507964648403498759416093361500737238880075161371325472061058118273651686304) (2490479965208308342870080404739996707599992095414497760469029367113183040895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2490479965208308342870080404739996707599992095414497760469029367113183040895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2490479965208308342870080404739996707599992095414497760469029367113183040895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (507964648403498759416093361500737238880075161371325472061058118273651686304 : Int) * 2490479965208308342870080404739996707599992095414497760469029367113183040895 = (507964648403498759416093361500737238880075161371325472061058118273651686304 : Int) * 2490479965208308342870080404739996707599992095414497760469029367113183040895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH3)) = q11EdgeS002G034082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 2 3 q11EdgeS002G034082E0LogH3 q11EdgeS002G034082E0LogH2 q11EdgeS002G034082E0LogH3_exact hBridge32
theorem q11EdgeS002G034082E0LogH1_exact : hsum (q11EdgeS002G034082E0LogY ^ 2) 1 5 = q11EdgeS002G034082E0LogH1 := by
  have hBridge1 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt2 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge6 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge8 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogH1 = N3.frac (1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891) (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E0LogH2 = N3.frac (507964648403498759416093361500737238880075161371325472061058118273651686304) (2490479965208308342870080404739996707599992095414497760469029367113183040895) := rfl
  have hInt19 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2490479965208308342870080404739996707599992095414497760469029367113183040895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1775360292761143248243958330331359673646843972835432744078752328789452230450789579443439357867702891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96776743039007637515625 : Int) * (507964648403498759416093361500737238880075161371325472061058118273651686304 : Int) * (1775360292761143248243958330331359673646843972835432744078752328789452230450789579443439357867702891 : Int) = (9831832850289052123301135656054058341016062936630038000806908625066777272392718350127190879700000 : Int) * 3564293464638750537428329 * 2490479965208308342870080404739996707599992095414497760469029367113183040895 := rfl
  have hBridge23 : ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH2) = N3.frac (9831832850289052123301135656054058341016062936630038000806908625066777272392718350127190879700000) (1775360292761143248243958330331359673646843972835432744078752328789452230450789579443439357867702891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1775360292761143248243958330331359673646843972835432744078752328789452230450789579443439357867702891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1775360292761143248243958330331359673646843972835432744078752328789452230450789579443439357867702891 + (9831832850289052123301135656054058341016062936630038000806908625066777272392718350127190879700000 : Int) * 3) * (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 : Int) = (1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891 : Int) * 3 * 1775360292761143248243958330331359673646843972835432744078752328789452230450789579443439357867702891 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH2)) = N3.frac (1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891) (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891 : Int) * 5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 = (1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891 : Int) * 5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH2)) = q11EdgeS002G034082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 1 4 q11EdgeS002G034082E0LogH2 q11EdgeS002G034082E0LogH1 q11EdgeS002G034082E0LogH2_exact hBridge32
theorem q11EdgeS002G034082E0LogH0_exact : hsum (q11EdgeS002G034082E0LogY ^ 2) 0 6 = q11EdgeS002G034082E0LogH0 := by
  have hBridge1 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt2 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge6 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge8 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E0LogH0 = N3.frac (6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764) (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E0LogH1 = N3.frac (1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891) (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673) := rfl
  have hInt19 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96776743039007637515625 : Int) * (1804855791312010404613861737299521848669892161645322858081173054664652562267967734493820930506802891 : Int) * (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) = (58222688379422408072039044862275116222467537468937968959855460164669515317181130254977000937981977277517341165082935890625 : Int) * 3564293464638750537428329 * 5326080878283429744731874990994079020940531918506298232236256986368356691352368738330318073603108673 := rfl
  have hBridge23 : ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH1) = N3.frac (58222688379422408072039044862275116222467537468937968959855460164669515317181130254977000937981977277517341165082935890625) (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 + (58222688379422408072039044862275116222467537468937968959855460164669515317181130254977000937981977277517341165082935890625 : Int) * 1) * (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) = (6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764 : Int) * 1 * 6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH1)) = N3.frac (6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764) (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764 : Int) * 6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 = (6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764 : Int) * 6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082E0LogY ^ 2) * q11EdgeS002G034082E0LogH1)) = q11EdgeS002G034082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 0 5 q11EdgeS002G034082E0LogH1 q11EdgeS002G034082E0LogH0 q11EdgeS002G034082E0LogH1_exact hBridge32
theorem q11EdgeS002G034082E0LogP0_exact : (q11EdgeS002G034082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082E0LogP0 := by
  have hBridge1 : q11EdgeS002G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082E0LogP1_exact : (q11EdgeS002G034082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082E0LogP1 := by
  have hBridge1 : q11EdgeS002G034082E0LogP1 = N3.frac (96776743039007637515625) (3564293464638750537428329) := rfl
  have hBridge2 : q11EdgeS002G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt4 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge8 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge10 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96776743039007637515625 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1 * 3564293464638750537428329 := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogP0 * (q11EdgeS002G034082E0LogY ^ 2)) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96776743039007637515625 : Int) * 3564293464638750537428329 = (96776743039007637515625 : Int) * 3564293464638750537428329 := rfl
  have hBridge19 : (q11EdgeS002G034082E0LogP0 * (q11EdgeS002G034082E0LogY ^ 2)) = q11EdgeS002G034082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 0 q11EdgeS002G034082E0LogP0 q11EdgeS002G034082E0LogP1 q11EdgeS002G034082E0LogP0_exact hBridge19
theorem q11EdgeS002G034082E0LogP2_exact : (q11EdgeS002G034082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082E0LogP2 := by
  have hBridge1 : q11EdgeS002G034082E0LogP2 = N3.frac (9365737993238113223295194003300394922119140625) (12704187902066508027772563095348291126708811732241) := rfl
  have hBridge2 : q11EdgeS002G034082E0LogP1 = N3.frac (96776743039007637515625) (3564293464638750537428329) := rfl
  have hBridge3 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt4 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge8 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge10 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge9.trans hBridge8
  have hInt11 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12704187902066508027772563095348291126708811732241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96776743039007637515625 : Int) * (96776743039007637515625 : Int) * (12704187902066508027772563095348291126708811732241 : Int) = (9365737993238113223295194003300394922119140625 : Int) * 3564293464638750537428329 * 3564293464638750537428329 := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogP1 * (q11EdgeS002G034082E0LogY ^ 2)) = N3.frac (9365737993238113223295194003300394922119140625) (12704187902066508027772563095348291126708811732241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12704187902066508027772563095348291126708811732241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12704187902066508027772563095348291126708811732241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9365737993238113223295194003300394922119140625 : Int) * 12704187902066508027772563095348291126708811732241 = (9365737993238113223295194003300394922119140625 : Int) * 12704187902066508027772563095348291126708811732241 := rfl
  have hBridge19 : (q11EdgeS002G034082E0LogP1 * (q11EdgeS002G034082E0LogY ^ 2)) = q11EdgeS002G034082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 1 q11EdgeS002G034082E0LogP1 q11EdgeS002G034082E0LogP2 q11EdgeS002G034082E0LogP1_exact hBridge19
theorem q11EdgeS002G034082E0LogP3_exact : (q11EdgeS002G034082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082E0LogP3 := by
  have hBridge1 : q11EdgeS002G034082E0LogP3 = N3.frac (906385619142275933922290031135144473463332102676917214969635009765625) (45281453912878333506728734631636303774545310825718141099436897583876055289) := rfl
  have hBridge2 : q11EdgeS002G034082E0LogP2 = N3.frac (9365737993238113223295194003300394922119140625) (12704187902066508027772563095348291126708811732241) := rfl
  have hBridge3 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt4 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge8 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge10 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge9.trans hBridge8
  have hInt11 : (12704187902066508027772563095348291126708811732241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45281453912878333506728734631636303774545310825718141099436897583876055289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9365737993238113223295194003300394922119140625 : Int) * (96776743039007637515625 : Int) * (45281453912878333506728734631636303774545310825718141099436897583876055289 : Int) = (906385619142275933922290031135144473463332102676917214969635009765625 : Int) * 12704187902066508027772563095348291126708811732241 * 3564293464638750537428329 := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogP2 * (q11EdgeS002G034082E0LogY ^ 2)) = N3.frac (906385619142275933922290031135144473463332102676917214969635009765625) (45281453912878333506728734631636303774545310825718141099436897583876055289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45281453912878333506728734631636303774545310825718141099436897583876055289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45281453912878333506728734631636303774545310825718141099436897583876055289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (906385619142275933922290031135144473463332102676917214969635009765625 : Int) * 45281453912878333506728734631636303774545310825718141099436897583876055289 = (906385619142275933922290031135144473463332102676917214969635009765625 : Int) * 45281453912878333506728734631636303774545310825718141099436897583876055289 := rfl
  have hBridge19 : (q11EdgeS002G034082E0LogP2 * (q11EdgeS002G034082E0LogY ^ 2)) = q11EdgeS002G034082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 2 q11EdgeS002G034082E0LogP2 q11EdgeS002G034082E0LogP3 q11EdgeS002G034082E0LogP2_exact hBridge19
theorem q11EdgeS002G034082E0LogP4_exact : (q11EdgeS002G034082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082E0LogP4 := by
  have hBridge1 : q11EdgeS002G034082E0LogP4 = N3.frac (87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625) (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081) := rfl
  have hBridge2 : q11EdgeS002G034082E0LogP3 = N3.frac (906385619142275933922290031135144473463332102676917214969635009765625) (45281453912878333506728734631636303774545310825718141099436897583876055289) := rfl
  have hBridge3 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt4 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge8 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge10 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge9.trans hBridge8
  have hInt11 : (45281453912878333506728734631636303774545310825718141099436897583876055289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (906385619142275933922290031135144473463332102676917214969635009765625 : Int) * (96776743039007637515625 : Int) * (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 : Int) = (87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625 : Int) * 45281453912878333506728734631636303774545310825718141099436897583876055289 * 3564293464638750537428329 := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogP3 * (q11EdgeS002G034082E0LogY ^ 2)) = N3.frac (87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625) (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625 : Int) * 161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 = (87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625 : Int) * 161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 := rfl
  have hBridge19 : (q11EdgeS002G034082E0LogP3 * (q11EdgeS002G034082E0LogY ^ 2)) = q11EdgeS002G034082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 3 q11EdgeS002G034082E0LogP3 q11EdgeS002G034082E0LogP4 q11EdgeS002G034082E0LogP3_exact hBridge19
theorem q11EdgeS002G034082E0LogP5_exact : (q11EdgeS002G034082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082E0LogP5 := by
  have hBridge1 : q11EdgeS002G034082E0LogP5 = N3.frac (8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625) (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649) := rfl
  have hBridge2 : q11EdgeS002G034082E0LogP4 = N3.frac (87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625) (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081) := rfl
  have hBridge3 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt4 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge8 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge10 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge9.trans hBridge8
  have hInt11 : (161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87717048157983880173159680169140579148150421691886289946590650587262308311522006988525390625 : Int) * (96776743039007637515625 : Int) * (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 : Int) = (8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625 : Int) * 161396390251013022567632575484669061240622179348675704007159302617222930040980870858494487078882081 * 3564293464638750537428329 := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogP4 * (q11EdgeS002G034082E0LogY ^ 2)) = N3.frac (8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625) (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625 : Int) * 575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 = (8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625 : Int) * 575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 := rfl
  have hBridge19 : (q11EdgeS002G034082E0LogP4 * (q11EdgeS002G034082E0LogY ^ 2)) = q11EdgeS002G034082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 4 q11EdgeS002G034082E0LogP4 q11EdgeS002G034082E0LogP5 q11EdgeS002G034082E0LogP4_exact hBridge19
theorem q11EdgeS002G034082E0LogP6_exact : (q11EdgeS002G034082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082E0LogP6 := by
  have hBridge1 : q11EdgeS002G034082E0LogP6 = N3.frac (821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625) (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521) := rfl
  have hBridge2 : q11EdgeS002G034082E0LogP5 = N3.frac (8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625) (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649) := rfl
  have hBridge3 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hInt4 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge8 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge10 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge9.trans hBridge8
  have hInt11 : (575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8488970229725464188147926671797662520451106686011236661403774546478509224463498364627786766738630831241607666015625 : Int) * (96776743039007637515625 : Int) * (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 : Int) = (821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625 : Int) * 575264098987971066728524174152387150535862256705426706453527885157030755388976559093082412844406153802142159754437979872649 * 3564293464638750537428329 := rfl
  have hBridge15 : (q11EdgeS002G034082E0LogP5 * (q11EdgeS002G034082E0LogY ^ 2)) = N3.frac (821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625) (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625 : Int) * 2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 = (821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625 : Int) * 2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 := rfl
  have hBridge19 : (q11EdgeS002G034082E0LogP5 * (q11EdgeS002G034082E0LogY ^ 2)) = q11EdgeS002G034082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0LogY ^ 2) 5 q11EdgeS002G034082E0LogP5 q11EdgeS002G034082E0LogP6 q11EdgeS002G034082E0LogP5_exact hBridge19
def q11EdgeS002G034082E0LogPositive : QI := ⟨((1920685914569 : Rat) / 1099511627776), ((1920685914869 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082E0LogPositive_exact : logPos q11EdgeS002G034082E0LogArgument q11EdgeS002G034082E0LogK = q11EdgeS002G034082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082E0LogArgument q11EdgeS002G034082E0LogK q11EdgeS002G034082E0LogDown q11EdgeS002G034082E0LogUp q11EdgeS002G034082E0LogY q11EdgeS002G034082E0LogH0 q11EdgeS002G034082E0LogP6 q11EdgeS002G034082E0LogPositive
    q11EdgeS002G034082E0LogDown_exact q11EdgeS002G034082E0LogUp_exact q11EdgeS002G034082E0LogY_exact q11EdgeS002G034082E0LogH0_exact q11EdgeS002G034082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E0LogDown = N3.frac (788422021651) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082E0LogUp = N3.frac (197105505413) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G034082E0LogY = N3.frac (-311089606125) (1887933649427) := rfl
  have hBridge7 : q11EdgeS002G034082E0LogH0 = N3.frac (6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764) (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139) := rfl
  have hBridge8 : q11EdgeS002G034082E0LogP6 = N3.frac (821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625) (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788422021651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788422021650 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1887933649427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887933649426 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-311089606125 : Int) * 1 < (0 : Int) * 1887933649427 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311089606124 rfl
  have hBridge16 : q11EdgeS002G034082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082E0LogY) = N3.frac (311089606125) (1887933649427) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-311089606125) (1887933649427))
  have hInt18 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-311089606125 : Int) * (6386127777247104142085804960538533772116952361228631739948662196892007824595923280278883542226449669101081098463900714489764 : Int) * (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 : Int) = (-1986657974887723364358329101127503639052873217490003769053302750551811913313963860542675861305971033117791901732817215801726763104204500 : Int) * 1887933649427 * 6327905088867681734013765915676258655894484823759693770988806736727338309278742150023906541288467691823563757298817778599139 := rfl
  have hBridge22 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0) = N3.frac (-1986657974887723364358329101127503639052873217490003769053302750551811913313963860542675861305971033117791901732817215801726763104204500) (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1986657974887723364358329101127503639052873217490003769053302750551811913313963860542675861305971033117791901732817215801726763104204500 : Int) * (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 : Int) = (-3973315949775446728716658202255007278105746434980007538106605501103623826627927721085351722611942066235583803465634431603453526208409000 : Int) * 1 * 11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) = N3.frac (-3973315949775446728716658202255007278105746434980007538106605501103623826627927721085351722611942066235583803465634431603453526208409000) (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3871038163377339567916392384518112139325130429177211908718406310791201819114784728456306520994788469761335134751381191253448083465849078812604288073030349122467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311089606125 : Int) * (821534890587926881894158336909374231672305043009622728456652291098166493714227860771508593404951114698492172942511388100683689117431640625 : Int) * (3871038163377339567916392384518112139325130429177211908718406310791201819114784728456306520994788469761335134751381191253448083465849078812604288073030349122467 : Int) = (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125 : Int) * 1887933649427 * 2050410068464124540153376547966077569150638782406642273173854564920658353016972797076333659140790067727755074210041676398851179988444405843384873521 := rfl
  have hBridge32 : ((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) = N3.frac (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125) (3871038163377339567916392384518112139325130429177211908718406310791201819114784728456306520994788469761335134751381191253448083465849078812604288073030349122467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1887933649427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-311089606125 : Int) * (-311089606125 : Int) * (3564293464638750537428329 : Int) = (96776743039007637515625 : Int) * 1887933649427 * 1887933649427 := rfl
  have hBridge37 : (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) = N3.frac (96776743039007637515625) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082E0LogY ^ 2) = (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogY) := pow_two q11EdgeS002G034082E0LogY
  have hBridge39 : (q11EdgeS002G034082E0LogY ^ 2) = N3.frac (96776743039007637515625) (3564293464638750537428329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3564293464638750537428329 - (96776743039007637515625 : Int) * 1) * (3564293464638750537428329 : Int) = (3467516721599742899912704 : Int) * 1 * 3564293464638750537428329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2)) = N3.frac (3467516721599742899912704) (3564293464638750537428329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3871038163377339567916392384518112139325130429177211908718406310791201819114784728456306520994788469761335134751381191253448083465849078812604288073030349122467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3564293464638750537428329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3765932770303503510021687783498200740036217943190415361196805247301589111027950391016999815355400418866675190639462404942240945278179871870508650870943715950592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3467516721599742899912704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125 : Int) * 3564293464638750537428329 * (3765932770303503510021687783498200740036217943190415361196805247301589111027950391016999815355400418866675190639462404942240945278179871870508650870943715950592 : Int) = (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125 : Int) * 3871038163377339567916392384518112139325130429177211908718406310791201819114784728456306520994788469761335134751381191253448083465849078812604288073030349122467 * (3467516721599742899912704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))) = N3.frac (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125) (3765932770303503510021687783498200740036217943190415361196805247301589111027950391016999815355400418866675190639462404942240945278179871870508650870943715950592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3765932770303503510021687783498200740036217943190415361196805247301589111027950391016999815355400418866675190639462404942240945278179871870508650870943715950592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125 : Int) * (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) = (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125 : Int) * 1 * 3765932770303503510021687783498200740036217943190415361196805247301589111027950391016999815355400418866675190639462404942240945278179871870508650870943715950592 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2)))) = N3.frac (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125) (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G034082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G034082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G034082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197105505413 : Int) * 1099511627776 - (788422021651 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G034082E0LogUp - q11EdgeS002G034082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788422021651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788422021651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788422021651 : Int) = (1 : Int) * 1099511627776 * (788422021651 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082E0LogUp - q11EdgeS002G034082E0LogDown) / q11EdgeS002G034082E0LogDown) = N3.frac (1) (788422021651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3973315949775446728716658202255007278105746434980007538106605501103623826627927721085351722611942066235583803465634431603453526208409000 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 - (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125 : Int) * 11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353) * (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) = (-626251795530358499942647205563547752499682651348775930324385227260668741595063400916934615933540461501425888040654271817886434725134190817530627909198831916125 : Int) * 11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) = N3.frac (-626251795530358499942647205563547752499682651348775930324385227260668741595063400916934615933540461501425888040654271817886434725134190817530627909198831916125) (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-626251795530358499942647205563547752499682651348775930324385227260668741595063400916934615933540461501425888040654271817886434725134190817530627909198831916125 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296) * (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 : Int) = (1568444598837331718760312855850293209081910646675356216248651472265683319852256274122513288558790413873326063898683613955349437744095770806270340493044858294651272077540871423 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) + ((q11EdgeS002G034082E0LogK : Rat) * L2.lo)) = N3.frac (1568444598837331718760312855850293209081910646675356216248651472265683319852256274122513288558790413873326063898683613955349437744095770806270340493044858294651272077540871423) (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3973315949775446728716658202255007278105746434980007538106605501103623826627927721085351722611942066235583803465634431603453526208409000 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 + (255570965530943143368753110967522279551161875900714719180427790373807458239231433515909946944399014896433628212081249992568700690753757953643798828125 : Int) * 11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353) * (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) = (-626251795019216568880760918826041530564638092246452178522955788899813160847448484438471748901720567612627858247787015393723934739996789436023112001911234259875 : Int) * 11946664947653647127213756601838383352884472538362705579930857480837646608876679683486762211789914064173243892909969156503341791990043353 * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) = N3.frac (-626251795019216568880760918826041530564638092246452178522955788899813160847448484438471748901720567612627858247787015393723934739996789436023112001911234259875) (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788422021651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-626251795019216568880760918826041530564638092246452178522955788899813160847448484438471748901720567612627858247787015393723934739996789436023112001911234259875 : Int) * 788422021651 + (1 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296) * (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) = (-626251795016828296694744710937913184443040421847469213609222998169252939904487163065579558994513898815021862889380055554385809064963163430551355390012718082979 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 * 788422021651 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) + ((q11EdgeS002G034082E0LogUp - q11EdgeS002G034082E0LogDown) / q11EdgeS002G034082E0LogDown)) = N3.frac (-626251795016828296694744710937913184443040421847469213609222998169252939904487163065579558994513898815021862889380055554385809064963163430551355390012718082979) (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-626251795016828296694744710937913184443040421847469213609222998169252939904487163065579558994513898815021862889380055554385809064963163430551355390012718082979 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296) * (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 : Int) = (1568444599082202001531209478403684581439124029957328156205896610436975350535950849299852575651747189668752206054477431900734721426981046167518659135233590270660527952320770817 : Int) * 1882966385151751755010843891749100370018108971595207680598402623650794555513975195508499907677700209433337595319731202471120472639089935935254325435471857975296 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) + ((q11EdgeS002G034082E0LogUp - q11EdgeS002G034082E0LogDown) / q11EdgeS002G034082E0LogDown)) + ((q11EdgeS002G034082E0LogK : Rat) * L2.hi)) = N3.frac (1568444599082202001531209478403684581439124029957328156205896610436975350535950849299852575651747189668752206054477431900734721426981046167518659135233590270660527952320770817) (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1920685914569 : Int) * 897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 ≤ (1568444598837331718760312855850293209081910646675356216248651472265683319852256274122513288558790413873326063898683613955349437744095770806270340493044858294651272077540871423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77140479360597942094356734059577944884059311362053609899888480865008790717052972662957424448472687608924356184687822854491410718429327665715376433662284246020829472251445248 rfl
  have hInt115 : (1568444598837331718760312855850293209081910646675356216248651472265683319852256274122513288558790413873326063898683613955349437744095770806270340493044858294651272077540871423 : Int) * 1099511627776 < ((1920685914569 : Int)+1) * 897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820727860727174310470475901700300390123660191847636331791702125657930202505171832934586247959488303980305988263273604105080653032357423096868511351043763753979170527748554751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) + ((q11EdgeS002G034082E0LogK : Rat) * L2.lo))) = N3.frac (1920685914569) 1099511627776 := root129_rdn_cert (1920685914569 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1920685914869 : Int)-1) * 897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 < (1568444599082202001531209478403684581439124029957328156205896610436975350535950849299852575651747189668752206054477431900734721426981046167518659135233590270660527952320770817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852229996514647567909419931530172965309080749211898759493629700591810352128959519209690954105810939729885924812594291587165653941316111269191731153871839567758837894707412991 rfl
  have hInt119 : (1568444599082202001531209478403684581439124029957328156205896610436975350535950849299852575651747189668752206054477431900734721426981046167518659135233590270660527952320770817 : Int) * 1099511627776 ≤ (1920685914869 : Int) * 897868340087772252564832635759878335007719503209689941691590606522938993222224805597543672407960991589230344447961426959572063750786750762583887784706048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45638343573124684655412704229705369698638753997791182197960905931128641093265286387852718302150051859344419635367135372406409809470639493392156630834208432241162105292587008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) + ((q11EdgeS002G034082E0LogUp - q11EdgeS002G034082E0LogDown) / q11EdgeS002G034082E0LogDown)) + ((q11EdgeS002G034082E0LogK : Rat) * L2.hi))) = N3.frac (1920685914869) 1099511627776 := root129_rup_cert (1920685914869 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082E0LogPositive.lo = N3.frac (1920685914569) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G034082E0LogPositive.hi = N3.frac (1920685914869) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1920685914569 : Int) * 1099511627776 = (1920685914569 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) + ((q11EdgeS002G034082E0LogK : Rat) * L2.lo))) = q11EdgeS002G034082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1920685914869 : Int) * 1099511627776 = (1920685914869 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082E0LogY * q11EdgeS002G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E0LogY) * q11EdgeS002G034082E0LogP6) / ((1 : Rat) - (q11EdgeS002G034082E0LogY ^ 2))))) + ((q11EdgeS002G034082E0LogUp - q11EdgeS002G034082E0LogDown) / q11EdgeS002G034082E0LogDown)) + ((q11EdgeS002G034082E0LogK : Rat) * L2.hi))) = q11EdgeS002G034082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082E0LogValue : QI := ⟨((1920685914569 : Rat) / 1099511627776), ((1920685914869 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082E0LogValue_exact : logI q11EdgeS002G034082E0LogArgument = q11EdgeS002G034082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082E0LogArgument q11EdgeS002G034082E0LogK q11EdgeS002G034082E0LogPositive q11EdgeS002G034082E0LogValue q11EdgeS002G034082E0LogK_exact q11EdgeS002G034082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E0LogArgument = N3.frac (568926946099617622944278373801288288715921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (568926946099617622944278373801288288715921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568926946099617622944278373801288288715920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082E0LogPositive.lo = N3.frac (1920685914569) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082E0LogPositive.hi = N3.frac (1920685914869) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G034082E0LogValue.lo = N3.frac (1920685914569) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082E0LogValue.hi = N3.frac (1920685914869) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1920685914569 : Int) * 1099511627776 = (1920685914569 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082E0LogPositive.lo = q11EdgeS002G034082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1920685914869 : Int) * 1099511627776 = (1920685914869 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G034082E0LogPositive.hi = q11EdgeS002G034082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082E0AtanMagnitude : Rat := ((751636128720348645161 : Rat) / 63008539912500000000)
def q11EdgeS002G034082E0AtanReduced : Rat := ((63008539912500000000 : Rat) / 751636128720348645161)
def q11EdgeS002G034082E0AtanRatio : Rat := ((63008539912500000000 : Rat) / 751636128720348645161)
def q11EdgeS002G034082E0AtanDown : Rat := ((92170426135 : Rat) / 1099511627776)
def q11EdgeS002G034082E0AtanUp : Rat := ((11521303267 : Rat) / 137438953472)
def q11EdgeS002G034082E0AtanIndex : Nat := 0
theorem q11EdgeS002G034082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082E0AtanArgument = q11EdgeS002G034082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082E0AtanArgument = N3.frac (751636128720348645161) (63008539912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (0 : Int) * 63008539912500000000 ≤ (751636128720348645161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751636128720348645161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082E0AtanMagnitude = N3.frac (751636128720348645161) (63008539912500000000) := rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751636128720348645161 : Int) * 63008539912500000000 = (751636128720348645161 : Int) * 63008539912500000000 := rfl
  have hBridge11 : q11EdgeS002G034082E0AtanArgument = q11EdgeS002G034082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082E0AtanMagnitude = q11EdgeS002G034082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G034082E0AtanMagnitude = N3.frac (751636128720348645161) (63008539912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (1 : Int) * 63008539912500000000 < (751636128720348645161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688627588807848645160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63008539912500000000 * (751636128720348645161 : Int) = (63008539912500000000 : Int) * 1 * (751636128720348645161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082E0AtanMagnitude) = N3.frac (63008539912500000000) (751636128720348645161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082E0AtanReduced = N3.frac (63008539912500000000) (751636128720348645161) := rfl
  have hInt14 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63008539912500000000 : Int) * 751636128720348645161 = (63008539912500000000 : Int) * 751636128720348645161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082E0AtanMagnitude) = q11EdgeS002G034082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082E0AtanIndex_exact : atIdx q11EdgeS002G034082E0AtanReduced = q11EdgeS002G034082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G034082E0AtanReduced = N3.frac (63008539912500000000) (751636128720348645161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751636128720348645161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751636128720348645160 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63008539912500000000 : Int) * 8 < (1 : Int) * 751636128720348645161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247567809420348645160 rfl
  have hBridge13 : q11EdgeS002G034082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082E0AtanIndex]
theorem q11EdgeS002G034082E0AtanRatio_exact : (q11EdgeS002G034082E0AtanReduced - (q11EdgeS002G034082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082E0AtanReduced * ((q11EdgeS002G034082E0AtanIndex : Rat) / 4)) = q11EdgeS002G034082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G034082E0AtanReduced = N3.frac (63008539912500000000) (751636128720348645161) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63008539912500000000 : Int) * 1 - (0 : Int) * 751636128720348645161) * (751636128720348645161 : Int) = (63008539912500000000 : Int) * 751636128720348645161 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082E0AtanReduced - ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (63008539912500000000) (751636128720348645161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63008539912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751636128720348645161 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082E0AtanReduced * ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082E0AtanReduced * ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63008539912500000000 : Int) * 1 * (751636128720348645161 : Int) = (63008539912500000000 : Int) * 751636128720348645161 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082E0AtanReduced - ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082E0AtanReduced * ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63008539912500000000) (751636128720348645161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082E0AtanRatio = N3.frac (63008539912500000000) (751636128720348645161) := rfl
  have hInt35 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751636128720348645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63008539912500000000 : Int) * 751636128720348645161 = (63008539912500000000 : Int) * 751636128720348645161 := rfl
  have hBridge38 : ((q11EdgeS002G034082E0AtanReduced - ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082E0AtanReduced * ((q11EdgeS002G034082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082E0AtanDown_exact : rdn q11EdgeS002G034082E0AtanRatio = q11EdgeS002G034082E0AtanDown := by
  have hBridge1 : q11EdgeS002G034082E0AtanRatio = N3.frac (63008539912500000000) (751636128720348645161) := rfl
  have hInt2 : 0 < (751636128720348645161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92170426135 : Int) * 751636128720348645161 ≤ (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365692739340724317265 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 < ((92170426135 : Int)+1) * 751636128720348645161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385943389379624327895 rfl
  have hBridge5 : (rdn q11EdgeS002G034082E0AtanRatio) = N3.frac (92170426135) 1099511627776 := root129_rdn_cert (92170426135 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92170426135 : Int) * 1099511627776 = (92170426135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082E0AtanRatio) = q11EdgeS002G034082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082E0AtanUp_exact : rup q11EdgeS002G034082E0AtanRatio = q11EdgeS002G034082E0AtanUp := by
  have hBridge1 : q11EdgeS002G034082E0AtanRatio = N3.frac (63008539912500000000) (751636128720348645161) := rfl
  have hInt2 : 0 < (751636128720348645161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92170426136 : Int)-1) * 751636128720348645161 < (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365692739340724317264 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 ≤ (92170426136 : Int) * 751636128720348645161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385943389379624327896 rfl
  have hBridge5 : (rup q11EdgeS002G034082E0AtanRatio) = N3.frac (92170426136) 1099511627776 := root129_rup_cert (92170426136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082E0AtanUp = N3.frac (11521303267) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92170426136 : Int) * 137438953472 = (11521303267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082E0AtanRatio) = q11EdgeS002G034082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082E0AtanH0 : Rat := ((1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G034082E0AtanH1 : Rat := ((491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G034082E0AtanH2 : Rat := ((1218312482829679640359410857424975565339667427425530759738944059864303795893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G034082E0AtanH3 : Rat := ((143902396327532146204106100522848806179605136768799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G034082E0AtanH4 : Rat := ((13221725528675753502423911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G034082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082E0AtanP1 : Rat := ((8495387453907491038225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G034082E0AtanP2 : Rat := ((72171607992008803169516756766308688411150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G034082E0AtanP3 : Rat := ((613125773063641198178895063797396116922367790265181231348107640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G034082E0AtanP4 : Rat := ((5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G034082E0AtanP5 : Rat := ((44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G034082E0AtanP6 : Rat := ((375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G034082E0AtanH6_exact : hsum (-q11EdgeS002G034082E0AtanDown ^ 2) 6 0 = q11EdgeS002G034082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge8 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (-8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082E0AtanH5_exact : hsum (-q11EdgeS002G034082E0AtanDown ^ 2) 5 1 = q11EdgeS002G034082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge8 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (-8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8495387453907491038225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH6)) = q11EdgeS002G034082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E0AtanDown ^ 2) 5 0 q11EdgeS002G034082E0AtanH6 q11EdgeS002G034082E0AtanH5 q11EdgeS002G034082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_312b12bd2ef21e7e : q11EdgeS002G034082E0AtanH4 = N3.frac (13221725528675753502423911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanH4_exact : hsum (-q11EdgeS002G034082E0AtanDown ^ 2) 4 2 = q11EdgeS002G034082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge8 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (-8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E0AtanH4 = N3.frac (13221725528675753502423911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_312b12bd2ef21e7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8495387453907491038225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8495387453907491038225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH5) = N3.frac (-8495387453907491038225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8495387453907491038225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13221725528675753502423911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH5)) = N3.frac (13221725528675753502423911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13221725528675753502423911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13221725528675753502423911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH5)) = q11EdgeS002G034082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E0AtanDown ^ 2) 4 1 q11EdgeS002G034082E0AtanH5 q11EdgeS002G034082E0AtanH4 q11EdgeS002G034082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09be827909f7a25e : q11EdgeS002G034082E0AtanH3 = N3.frac (143902396327532146204106100522848806179605136768799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanH3_exact : hsum (-q11EdgeS002G034082E0AtanDown ^ 2) 3 3 = q11EdgeS002G034082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge8 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (-8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E0AtanH3 = N3.frac (143902396327532146204106100522848806179605136768799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09be827909f7a25e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E0AtanH4 = N3.frac (13221725528675753502423911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_312b12bd2ef21e7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8495387453907491038225 : Int) * (13221725528675753502423911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-112323681175320385436956845151887538047454997975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH4) = N3.frac (-112323681175320385436956845151887538047454997975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-112323681175320385436956845151887538047454997975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143902396327532146204106100522848806179605136768799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH4)) = N3.frac (143902396327532146204106100522848806179605136768799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143902396327532146204106100522848806179605136768799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143902396327532146204106100522848806179605136768799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH4)) = q11EdgeS002G034082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E0AtanDown ^ 2) 3 2 q11EdgeS002G034082E0AtanH4 q11EdgeS002G034082E0AtanH3 q11EdgeS002G034082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e711ce3ae12fb32d : q11EdgeS002G034082E0AtanH2 = N3.frac (1218312482829679640359410857424975565339667427425530759738944059864303795893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanH2_exact : hsum (-q11EdgeS002G034082E0AtanDown ^ 2) 2 4 = q11EdgeS002G034082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge8 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (-8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E0AtanH2 = N3.frac (1218312482829679640359410857424975565339667427425530759738944059864303795893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e711ce3ae12fb32d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E0AtanH3 = N3.frac (143902396327532146204106100522848806179605136768799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09be827909f7a25e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8495387453907491038225 : Int) * (143902396327532146204106100522848806179605136768799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1222506612348140008362862117973393225755782621854635647865807526296341775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH3) = N3.frac (-1222506612348140008362862117973393225755782621854635647865807526296341775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1222506612348140008362862117973393225755782621854635647865807526296341775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218312482829679640359410857424975565339667427425530759738944059864303795893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH3)) = N3.frac (1218312482829679640359410857424975565339667427425530759738944059864303795893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218312482829679640359410857424975565339667427425530759738944059864303795893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218312482829679640359410857424975565339667427425530759738944059864303795893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH3)) = q11EdgeS002G034082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E0AtanDown ^ 2) 2 3 q11EdgeS002G034082E0AtanH3 q11EdgeS002G034082E0AtanH2 q11EdgeS002G034082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee22737ab32ee1bf : q11EdgeS002G034082E0AtanH1 = N3.frac (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanH1_exact : hsum (-q11EdgeS002G034082E0AtanDown ^ 2) 1 5 = q11EdgeS002G034082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge8 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (-8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E0AtanH1 = N3.frac (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee22737ab32ee1bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E0AtanH2 = N3.frac (1218312482829679640359410857424975565339667427425530759738944059864303795893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e711ce3ae12fb32d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8495387453907491038225 : Int) * (1218312482829679640359410857424975565339667427425530759738944059864303795893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2070007316314029202528894974262803135554424174395798645328478533933450945012223746976149412201985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH2) = N3.frac (-2070007316314029202528894974262803135554424174395798645328478533933450945012223746976149412201985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2070007316314029202528894974262803135554424174395798645328478533933450945012223746976149412201985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH2)) = N3.frac (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH2)) = q11EdgeS002G034082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E0AtanDown ^ 2) 1 4 q11EdgeS002G034082E0AtanH2 q11EdgeS002G034082E0AtanH1 q11EdgeS002G034082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5ede876c49b7145 : q11EdgeS002G034082E0AtanH0 = N3.frac (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanH0_exact : hsum (-q11EdgeS002G034082E0AtanDown ^ 2) 0 6 = q11EdgeS002G034082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge8 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (-8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E0AtanH0 = N3.frac (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5ede876c49b7145
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E0AtanH1 = N3.frac (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee22737ab32ee1bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8495387453907491038225 : Int) * (491342997981416199830721119150903735337670320489990991212438132872999305710315743308328092670147071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4174149140616616878575588386016920784467164720169771338923410586884297476943626260378697793864825951744265940925232788975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH1) = N3.frac (-4174149140616616878575588386016920784467164720169771338923410586884297476943626260378697793864825951744265940925232788975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4174149140616616878575588386016920784467164720169771338923410586884297476943626260378697793864825951744265940925232788975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH1)) = N3.frac (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082E0AtanDown ^ 2)) * q11EdgeS002G034082E0AtanH1)) = q11EdgeS002G034082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E0AtanDown ^ 2) 0 5 q11EdgeS002G034082E0AtanH1 q11EdgeS002G034082E0AtanH0 q11EdgeS002G034082E0AtanH1_exact hBridge33
theorem q11EdgeS002G034082E0AtanP0_exact : (q11EdgeS002G034082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79e9915ebb58010f : q11EdgeS002G034082E0AtanP1 = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanP1_exact : (q11EdgeS002G034082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G034082E0AtanP1 = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79e9915ebb58010f
  have hBridge2 : q11EdgeS002G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge10 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8495387453907491038225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0AtanP0 * (q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8495387453907491038225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8495387453907491038225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E0AtanP0 * (q11EdgeS002G034082E0AtanDown ^ 2)) = q11EdgeS002G034082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0AtanDown ^ 2) 0 q11EdgeS002G034082E0AtanP0 q11EdgeS002G034082E0AtanP1 q11EdgeS002G034082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4861cab3b496d253 : q11EdgeS002G034082E0AtanP2 = N3.frac (72171607992008803169516756766308688411150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanP2_exact : (q11EdgeS002G034082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G034082E0AtanP2 = N3.frac (72171607992008803169516756766308688411150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4861cab3b496d253
  have hBridge2 : q11EdgeS002G034082E0AtanP1 = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79e9915ebb58010f
  have hBridge3 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge10 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8495387453907491038225 : Int) * (8495387453907491038225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (72171607992008803169516756766308688411150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0AtanP1 * (q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (72171607992008803169516756766308688411150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72171607992008803169516756766308688411150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (72171607992008803169516756766308688411150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E0AtanP1 * (q11EdgeS002G034082E0AtanDown ^ 2)) = q11EdgeS002G034082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0AtanDown ^ 2) 1 q11EdgeS002G034082E0AtanP1 q11EdgeS002G034082E0AtanP2 q11EdgeS002G034082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_849a99b5d6148806 : q11EdgeS002G034082E0AtanP3 = N3.frac (613125773063641198178895063797396116922367790265181231348107640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanP3_exact : (q11EdgeS002G034082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G034082E0AtanP3 = N3.frac (613125773063641198178895063797396116922367790265181231348107640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_849a99b5d6148806
  have hBridge2 : q11EdgeS002G034082E0AtanP2 = N3.frac (72171607992008803169516756766308688411150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4861cab3b496d253
  have hBridge3 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge10 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72171607992008803169516756766308688411150625 : Int) * (8495387453907491038225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (613125773063641198178895063797396116922367790265181231348107640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0AtanP2 * (q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (613125773063641198178895063797396116922367790265181231348107640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (613125773063641198178895063797396116922367790265181231348107640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (613125773063641198178895063797396116922367790265181231348107640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E0AtanP2 * (q11EdgeS002G034082E0AtanDown ^ 2)) = q11EdgeS002G034082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0AtanDown ^ 2) 2 q11EdgeS002G034082E0AtanP2 q11EdgeS002G034082E0AtanP3 q11EdgeS002G034082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_828bfdafa56f342a : q11EdgeS002G034082E0AtanP4 = N3.frac (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanP4_exact : (q11EdgeS002G034082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G034082E0AtanP4 = N3.frac (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_828bfdafa56f342a
  have hBridge2 : q11EdgeS002G034082E0AtanP3 = N3.frac (613125773063641198178895063797396116922367790265181231348107640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_849a99b5d6148806
  have hBridge3 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge10 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (613125773063641198178895063797396116922367790265181231348107640625 : Int) * (8495387453907491038225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0AtanP3 * (q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E0AtanP3 * (q11EdgeS002G034082E0AtanDown ^ 2)) = q11EdgeS002G034082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0AtanDown ^ 2) 3 q11EdgeS002G034082E0AtanP3 q11EdgeS002G034082E0AtanP4 q11EdgeS002G034082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b93dd3bc1f5f41e : q11EdgeS002G034082E0AtanP5 = N3.frac (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanP5_exact : (q11EdgeS002G034082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G034082E0AtanP5 = N3.frac (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b93dd3bc1f5f41e
  have hBridge2 : q11EdgeS002G034082E0AtanP4 = N3.frac (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_828bfdafa56f342a
  have hBridge3 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge10 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5208741000152188949862901064322281966502030913667619213278852289162936197304836437890625 : Int) * (8495387453907491038225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0AtanP4 * (q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E0AtanP4 * (q11EdgeS002G034082E0AtanDown ^ 2)) = q11EdgeS002G034082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0AtanDown ^ 2) 4 q11EdgeS002G034082E0AtanP4 q11EdgeS002G034082E0AtanP5 q11EdgeS002G034082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bddf4d9f1fba4b76 : q11EdgeS002G034082E0AtanP6 = N3.frac (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanP6_exact : (q11EdgeS002G034082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G034082E0AtanP6 = N3.frac (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bddf4d9f1fba4b76
  have hBridge2 : q11EdgeS002G034082E0AtanP5 = N3.frac (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b93dd3bc1f5f41e
  have hBridge3 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92170426135 : Int) * (92170426135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8495387453907491038225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E0AtanDown ^ 2) = (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanDown) := pow_two q11EdgeS002G034082E0AtanDown
  have hBridge10 : (q11EdgeS002G034082E0AtanDown ^ 2) = N3.frac (8495387453907491038225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44250272943346462873223770605141316724821804890772141182286165830017519413551930776554828877163299010244140625 : Int) * (8495387453907491038225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E0AtanP5 * (q11EdgeS002G034082E0AtanDown ^ 2)) = N3.frac (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E0AtanP5 * (q11EdgeS002G034082E0AtanDown ^ 2)) = q11EdgeS002G034082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E0AtanDown ^ 2) 5 q11EdgeS002G034082E0AtanP5 q11EdgeS002G034082E0AtanP6 q11EdgeS002G034082E0AtanP5_exact hBridge19
def q11EdgeS002G034082E0AtanSeries : QI := ⟨((2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Rat) / (9009 * 2 ^ 520)), ((2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G034082E0AtanShifted : QI := ⟨((2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Rat) / (9009 * 2 ^ 520)), ((2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G034082E0AtanPositive : QI := ⟨((4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G034082E0AtanValue : QI := ⟨((1635153394893 : Rat) / 1099511627776), ((1635153394895 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_85b25d27b186aede : q11EdgeS002G034082E0AtanSeries.lo = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fde3ee01931fdce4 : q11EdgeS002G034082E0AtanSeries.hi = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanSeries_exact : atser q11EdgeS002G034082E0AtanRatio = q11EdgeS002G034082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082E0AtanRatio q11EdgeS002G034082E0AtanDown q11EdgeS002G034082E0AtanUp q11EdgeS002G034082E0AtanH0 q11EdgeS002G034082E0AtanP6 q11EdgeS002G034082E0AtanSeries
    q11EdgeS002G034082E0AtanDown_exact q11EdgeS002G034082E0AtanUp_exact q11EdgeS002G034082E0AtanH0_exact q11EdgeS002G034082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E0AtanDown = N3.frac (92170426135) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082E0AtanUp = N3.frac (11521303267) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G034082E0AtanH0 = N3.frac (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5ede876c49b7145
  have hBridge7 : q11EdgeS002G034082E0AtanP6 = N3.frac (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bddf4d9f1fba4b76
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92170426135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92170426135 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (92170426135 : Int) * (1785325016373611035752976397812070308126018949710482123052723523495784504580727321617965532029270691233336632236188780120593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (164554167548631581534090555180935801946555919875900272158069034232945142663335496741765080758879870904242646111115297832020873498898055 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanH0) = N3.frac (164554167548631581534090555180935801946555919875900272158069034232945142663335496741765080758879870904242646111115297832020873498898055) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92170426135 : Int) * (375923213594887646660212658658971015535159144967331780030383672171227316804210108445611774604984240790089523944065148211504150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (34649002791079419650119110298318656142489323466681210819328546311568162475796692057506599736114968768582000506723770614856270650825032958984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanP6) = N3.frac (34649002791079419650119110298318656142489323466681210819328546311568162475796692057506599736114968768582000506723770614856270650825032958984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34649002791079419650119110298318656142489323466681210819328546311568162475796692057506599736114968768582000506723770614856270650825032958984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (34649002791079419650119110298318656142489323466681210819328546311568162475796692057506599736114968768582000506723770614856270650825032958984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanP6) / (13 : Rat)) = N3.frac (34649002791079419650119110298318656142489323466681210819328546311568162475796692057506599736114968768582000506723770614856270650825032958984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((164554167548631581534090555180935801946555919875900272158069034232945142663335496741765080758879870904242646111115297832020873498898055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (34649002791079419650119110298318656142489323466681210819328546311568162475796692057506599736114968768582000506723770614856270650825032958984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanH0) - ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanP6) / (13 : Rat))) = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((164554167548631581534090555180935801946555919875900272158069034232945142663335496741765080758879870904242646111115297832020873498898055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (34649002791079419650119110298318656142489323466681210819328546311568162475796692057506599736114968768582000506723770614856270650825032958984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2586139164371545851752092417936069555169254577584824353250472891514174899556976717683138321679012533263274914051343122058219339140280721280275466392427813711715 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanH0) + ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanP6) / (13 : Rat))) = N3.frac (2586139164371545851752092417936069555169254577584824353250472891514174899556976717683138321679012533263274914051343122058219339140280721280275466392427813711715) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11521303267 : Int) * 1099511627776 - (92170426135 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G034082E0AtanUp - q11EdgeS002G034082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2586139164371545851752092417936069555169254577584824353250472891514174899556976717683138321679012533263274914051343122058219339140280721280275466392427813711715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanH0) + ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G034082E0AtanUp - q11EdgeS002G034082E0AtanDown)) = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082E0AtanSeries.lo = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85b25d27b186aede
  have hBridge52 : q11EdgeS002G034082E0AtanSeries.hi = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde3ee01931fdce4
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanH0) - ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanP6) / (13 : Rat))) = q11EdgeS002G034082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanH0) + ((q11EdgeS002G034082E0AtanDown * q11EdgeS002G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G034082E0AtanUp - q11EdgeS002G034082E0AtanDown)) = q11EdgeS002G034082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8cffcc478e816743 : q11EdgeS002G034082E0AtanShifted.lo = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7d93314491a5945 : q11EdgeS002G034082E0AtanShifted.hi = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanShifted_exact : atanS q11EdgeS002G034082E0AtanReduced = q11EdgeS002G034082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082E0AtanReduced q11EdgeS002G034082E0AtanRatio q11EdgeS002G034082E0AtanIndex q11EdgeS002G034082E0AtanSeries q11EdgeS002G034082E0AtanShifted
    q11EdgeS002G034082E0AtanIndex_exact q11EdgeS002G034082E0AtanRatio_exact q11EdgeS002G034082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E0AtanSeries.lo = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85b25d27b186aede
  have hBridge5 : q11EdgeS002G034082E0AtanSeries.hi = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde3ee01931fdce4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082E0AtanSeries.lo) = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082E0AtanSeries.hi) = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082E0AtanShifted.lo = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cffcc478e816743
  have hBridge17 : q11EdgeS002G034082E0AtanShifted.hi = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7d93314491a5945
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082E0AtanSeries.lo) = q11EdgeS002G034082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082E0AtanSeries.hi) = q11EdgeS002G034082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54ae6dc635990166 : q11EdgeS002G034082E0AtanPositive.lo = N3.frac (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_504d5062152d2ad4 : q11EdgeS002G034082E0AtanPositive.hi = N3.frac (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E0AtanPositive_exact : atanP q11EdgeS002G034082E0AtanMagnitude = q11EdgeS002G034082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082E0AtanMagnitude q11EdgeS002G034082E0AtanReduced q11EdgeS002G034082E0AtanShifted q11EdgeS002G034082E0AtanPositive
    q11EdgeS002G034082E0AtanReduced_exact q11EdgeS002G034082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E0AtanMagnitude = N3.frac (751636128720348645161) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (1 : Int) * 63008539912500000000 < (751636128720348645161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688627588807848645160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082E0AtanShifted.lo = N3.frac (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cffcc478e816743
  have hBridge24 : q11EdgeS002G034082E0AtanShifted.hi = N3.frac (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7d93314491a5945
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2586139164399669684441889191948586364612461212833313473917741616612265044606241691678165590150676370945773913219522002880692091405945812093170174554752181907299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082E0AtanShifted.hi) = N3.frac (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2586139164371497828234223981860434490082381107927410863048148071355979310191788884209946867463820829116040658704629867405517019994208530489153422896746661367965 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082E0AtanShifted.lo) = N3.frac (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082E0AtanPositive.lo = N3.frac (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54ae6dc635990166
  have hBridge46 : q11EdgeS002G034082E0AtanPositive.hi = N3.frac (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_504d5062152d2ad4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082E0AtanShifted.hi) = q11EdgeS002G034082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082E0AtanShifted.lo) = q11EdgeS002G034082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082E0AtanValue_exact : atanI q11EdgeS002G034082E0AtanArgument = q11EdgeS002G034082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082E0AtanArgument q11EdgeS002G034082E0AtanMagnitude q11EdgeS002G034082E0AtanPositive q11EdgeS002G034082E0AtanValue
    q11EdgeS002G034082E0AtanMagnitude_exact q11EdgeS002G034082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E0AtanArgument = N3.frac (751636128720348645161) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (0 : Int) * 63008539912500000000 ≤ (751636128720348645161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751636128720348645161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082E0AtanPositive.lo = N3.frac (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54ae6dc635990166
  have hBridge10 : q11EdgeS002G034082E0AtanPositive.hi = N3.frac (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_504d5062152d2ad4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1635153394893 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83003644408315314542900670729380294439087452316684253286724087821349100570262265491393984775673096852439886859153702066340136208075816933774556459086526400112748749737951232 rfl
  have hInt13 : (4385641145718070828747251692954691862119103686501470009880994497807871567299510359620406874683383730697556816651871453263083355737100817799952346330427561324415081633196780557 : Int) * 1099511627776 < ((1635153394893 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2865993954245318896151981927142603781792885366963512815558773105696457836610709041002944041400733958324793926871365165905863690214112333667969114046182311999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G034082E0AtanPositive.lo) = N3.frac (1635153394893) 1099511627776 := root129_rdn_cert (1635153394893 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1635153394895 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88039291447842387203274556678780392685492469178819851019520698282351649232800400714053311046398766739940750755807395716475386973227912544089814818397611705878453218101428223 rfl
  have hInt17 : (4385641145720757506333070709925177886197068465940748926202324034417880124666600547716236372882363036943710038165780768914943709930316370056456198376700710685987604612187968499 : Int) * 1099511627776 ≤ (1635153394895 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2860958307205791823491608041193203683546480350101377217825976495235455287948170905780284715130008288437293062974711472255728439448960238057653855686871226694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G034082E0AtanPositive.hi) = N3.frac (1635153394895) 1099511627776 := root129_rup_cert (1635153394895 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082E0AtanValue.lo = N3.frac (1635153394893) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082E0AtanValue.hi = N3.frac (1635153394895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635153394893 : Int) * 1099511627776 = (1635153394893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082E0AtanPositive.lo) = q11EdgeS002G034082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635153394895 : Int) * 1099511627776 = (1635153394895 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082E0AtanPositive.hi) = q11EdgeS002G034082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082E0 : EV := ⟨⟨((-1250762005 : Rat) / 274877906944), ((-1250761915 : Rat) / 274877906944)⟩, ⟨((1920685914569 : Rat) / 2199023255552), ((1920685914869 : Rat) / 2199023255552)⟩, ⟨((1635153394893 : Rat) / 1099511627776), ((1635153394895 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082E0AtU_exact : edge q11EdgeS002G034082E0U q11EdgeS002G034082Y = q11EdgeS002G034082E0 := by
  refine q11Edge082_exact q11EdgeS002G034082E0U q11EdgeS002G034082Y q11EdgeS002G034082E0LogArgument q11EdgeS002G034082E0AtanArgument q11EdgeS002G034082E0LogValue q11EdgeS002G034082E0AtanValue q11EdgeS002G034082E0
    q11EdgeS002G034082E0LogArgument_exact q11EdgeS002G034082E0AtanArgument_exact q11EdgeS002G034082E0LogValue_exact q11EdgeS002G034082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E0U = N3.frac (751636128720348645161) (314922578426440445000) := rfl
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
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (751636128720348645161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751636128720348645161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082E0LogValue.lo = N3.frac (1920685914569) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082E0LogValue.hi = N3.frac (1920685914869) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1920685914569 : Int) * (2199023255552 : Int) = (1920685914569 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.lo) = N3.frac (1920685914569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1920685914869 : Int) * (2199023255552 : Int) = (1920685914869 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.hi) = N3.frac (1920685914869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082E0AtanValue.lo = N3.frac (1635153394893) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082E0AtanValue.hi = N3.frac (1635153394895) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1920685914569 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278337340983 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.lo) - (1 : Rat)) = N3.frac (-278337340983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751636128720348645161 : Int) * (-278337340983 : Int) * (692522073658141108718943600640000 : Int) = (-209208401454777760298819329933263 : Int) * 314922578426440445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.lo) - (1 : Rat))) = N3.frac (-209208401454777760298819329933263) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1635153394893 : Int) * (2164131480181690964746698752 : Int) = (643928924657346651042890625 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.lo) = N3.frac (643928924657346651042890625) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-209208401454777760298819329933263 : Int) * 2164131480181690964746698752 + (643928924657346651042890625 : Int) * 692522073658141108718943600640000) * (692522073658141108718943600640000 : Int) = (-3151145564426831965094329933263 : Int) * 692522073658141108718943600640000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.lo)) = N3.frac (-3151145564426831965094329933263) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1920685914869 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278337340683 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.hi) - (1 : Rat)) = N3.frac (-278337340683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751636128720348645161 : Int) * (-278337340683 : Int) * (692522073658141108718943600640000 : Int) = (-209208401229286921682714736384963 : Int) * 314922578426440445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.hi) - (1 : Rat))) = N3.frac (-209208401229286921682714736384963) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1635153394895 : Int) * (2164131480181690964746698752 : Int) = (643928924658134257791796875 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.hi) = N3.frac (643928924658134257791796875) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-209208401229286921682714736384963 : Int) * 2164131480181690964746698752 + (643928924658134257791796875 : Int) * 692522073658141108718943600640000) * (692522073658141108718943600640000 : Int) = (-3151145338683959189339736384963 : Int) * 692522073658141108718943600640000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.hi)) = N3.frac (-3151145338683959189339736384963) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692522073658141108718943600640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-5003048020 : Int) * 692522073658141108718943600640000 ≤ (-3151145564426831965094329933263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519588736465219999363620155686912 rfl
  have hInt80 : (-3151145564426831965094329933263 : Int) * 1099511627776 < ((-5003048020 : Int)+1) * 692522073658141108718943600640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172933337192921109355323444953087 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.lo))) = N3.frac (-5003048020) 1099511627776 := root129_rdn_cert (-5003048020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692522073658141108718943600640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-5003047660 : Int)-1) * 692522073658141108718943600640000 < (-3151145338683959189339736384963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111077797692970548263468203507711 rfl
  have hInt84 : (-3151145338683959189339736384963 : Int) * 1099511627776 ≤ (-5003047660 : Int) * 692522073658141108718943600640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581444275965170560455475397132288 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.hi))) = N3.frac (-5003047660) 1099511627776 := root129_rup_cert (-5003047660 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082E0.g.lo = N3.frac (-1250762005) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-5003048020 : Int) * 274877906944 = (-1250762005 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.lo))) = q11EdgeS002G034082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082E0.g.hi = N3.frac (-1250761915) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-5003047660 : Int) * 274877906944 = (-1250761915 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E0AtanValue.hi))) = q11EdgeS002G034082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082E0.l.lo = N3.frac (1920685914569) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1920685914569 : Int) * 2199023255552 = (1920685914569 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.lo) = q11EdgeS002G034082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082E0.l.hi = N3.frac (1920685914869) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1920685914869 : Int) * 2199023255552 = (1920685914869 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E0LogValue.hi) = q11EdgeS002G034082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082E0.a.lo = N3.frac (1635153394893) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1635153394893 : Int) * 1099511627776 = (1635153394893 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082E0AtanValue.lo = q11EdgeS002G034082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082E0.a.hi = N3.frac (1635153394895) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1635153394895 : Int) * 1099511627776 = (1635153394895 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082E0AtanValue.hi = q11EdgeS002G034082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082E0_exact : edge (q11EdgeS002G034082X) q11EdgeS002G034082Y = q11EdgeS002G034082E0 := by
  rw [q11EdgeS002G034082E0U_exact]
  exact q11EdgeS002G034082E0AtU_exact

end Li2Lean.P0.Q11Data
end
