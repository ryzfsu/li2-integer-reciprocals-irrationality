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
def q11EdgeS002G034082E2U : Rat := ((121790971867467755161 : Rat) / 314922578426440445000)
def q11EdgeS002G034082E2LogArgument : Rat := ((18803116930327427684653458906064642135921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082E2AtanArgument : Rat := ((121790971867467755161 : Rat) / 63008539912500000000)
theorem q11EdgeS002G034082E2U_exact : q11EdgeS002G034082X - 2 = q11EdgeS002G034082E2U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 1 - (2 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (121790971867467755161 : Int) * 314922578426440445000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082X - (2 : Rat)) = N3.frac (121790971867467755161) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082E2U = N3.frac (121790971867467755161) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (121790971867467755161 : Int) * 314922578426440445000 = (121790971867467755161 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X - (2 : Rat)) = q11EdgeS002G034082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082E2LogArgument_exact : q11EdgeS002G034082E2U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082E2LogArgument := by
  have hBridge1 : q11EdgeS002G034082E2U = N3.frac (121790971867467755161) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121790971867467755161 : Int) * (121790971867467755161 : Int) * (99176230402757532787585873131798025000000 : Int) = (14833040828422322176997208906064642135921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082E2U * q11EdgeS002G034082E2U) = N3.frac (14833040828422322176997208906064642135921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2U ^ 2) = (q11EdgeS002G034082E2U * q11EdgeS002G034082E2U) := pow_two q11EdgeS002G034082E2U
  have hBridge8 : (q11EdgeS002G034082E2U ^ 2) = N3.frac (14833040828422322176997208906064642135921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14833040828422322176997208906064642135921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (18803116930327427684653458906064642135921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082E2U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (18803116930327427684653458906064642135921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082E2LogArgument = N3.frac (18803116930327427684653458906064642135921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18803116930327427684653458906064642135921 : Int) * 99176230402757532787585873131798025000000 = (18803116930327427684653458906064642135921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082E2U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082E2AtanArgument_exact : q11EdgeS002G034082E2U / q11EdgeS002G034082Y = q11EdgeS002G034082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G034082E2U = N3.frac (121790971867467755161) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121790971867467755161 : Int) * 62984515685288089 * (63008539912500000000 : Int) = (121790971867467755161 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082E2U / q11EdgeS002G034082Y) = N3.frac (121790971867467755161) (63008539912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082E2AtanArgument = N3.frac (121790971867467755161) (63008539912500000000) := rfl
  have hInt10 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (121790971867467755161 : Int) * 63008539912500000000 = (121790971867467755161 : Int) * 63008539912500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082E2U / q11EdgeS002G034082Y) = q11EdgeS002G034082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082E2LogK : Int := -2
def q11EdgeS002G034082E2LogDown : Rat := ((833838738147 : Rat) / 1099511627776)
def q11EdgeS002G034082E2LogUp : Rat := ((208459684537 : Rat) / 274877906944)
def q11EdgeS002G034082E2LogY : Rat := ((-265672889629 : Rat) / 1933350365923)
theorem q11EdgeS002G034082E2LogK_exact : logRed q11EdgeS002G034082E2LogArgument = q11EdgeS002G034082E2LogK := by
  have hBridge1 : q11EdgeS002G034082E2LogArgument = N3.frac (18803116930327427684653458906064642135921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-32772799147560479794352391435753479817519 : Int) * 18803116930327427684653458906064642135921 + (6213492608089496795114928084660010060459 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082E2LogArgument.num = (18803116930327427684653458906064642135921 : Int) ∧ q11EdgeS002G034082E2LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (-32772799147560479794352391435753479817519) (6213492608089496795114928084660010060459) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18803116930327427684653458906064642135921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18803116930327427684653458906064642135921 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18803116930327427684653458906064642135921 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12397028800344691598448234141474753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18803116930327427684653458906064642135921 : Int) * 8 * (12397028800344691598448234141474753125000 : Int) = (18803116930327427684653458906064642135921 : Int) * 99176230402757532787585873131798025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G034082E2LogArgument / pow2z (-3 : Int)) = N3.frac (18803116930327427684653458906064642135921) (12397028800344691598448234141474753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12397028800344691598448234141474753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12397028800344691598448234141474753124999 rfl
  have hInt42 : (4 : Int) * 12397028800344691598448234141474753125000 < (18803116930327427684653458906064642135921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6821235589603516660167440152294913907762 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G034082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G034082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18803116930327427684653458906064642135921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G034082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G034082E2LogDown_exact : rdn (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK) = q11EdgeS002G034082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G034082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G034082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G034082E2LogArgument = N3.frac (18803116930327427684653458906064642135921) (99176230402757532787585873131798025000000) := rfl
  have hInt11 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18803116930327427684653458906064642135921 : Int) * 4 * (24794057600689383196896468282949506250000 : Int) = (18803116930327427684653458906064642135921 : Int) * 99176230402757532787585873131798025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK) = N3.frac (18803116930327427684653458906064642135921) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24794057600689383196896468282949506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (833838738147 : Int) * 24794057600689383196896468282949506250000 ≤ (18803116930327427684653458906064642135921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23904712012355456620434906328726232191696 rfl
  have hInt19 : (18803116930327427684653458906064642135921 : Int) * 1099511627776 < ((833838738147 : Int)+1) * 24794057600689383196896468282949506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889345588333926576461561954223274058303 rfl
  have hBridge20 : (rdn (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK)) = N3.frac (833838738147) 1099511627776 := root129_rdn_cert (833838738147 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G034082E2LogDown = N3.frac (833838738147) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (833838738147 : Int) * 1099511627776 = (833838738147 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK)) = q11EdgeS002G034082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G034082E2LogUp_exact : rup (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK) = q11EdgeS002G034082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G034082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G034082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G034082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G034082E2LogArgument = N3.frac (18803116930327427684653458906064642135921) (99176230402757532787585873131798025000000) := rfl
  have hInt18 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18803116930327427684653458906064642135921 : Int) * 4 * (24794057600689383196896468282949506250000 : Int) = (18803116930327427684653458906064642135921 : Int) * 99176230402757532787585873131798025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK) = N3.frac (18803116930327427684653458906064642135921) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24794057600689383196896468282949506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((833838738148 : Int)-1) * 24794057600689383196896468282949506250000 < (18803116930327427684653458906064642135921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23904712012355456620434906328726232191695 rfl
  have hInt26 : (18803116930327427684653458906064642135921 : Int) * 1099511627776 ≤ (833838738148 : Int) * 24794057600689383196896468282949506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 889345588333926576461561954223274058304 rfl
  have hBridge27 : (rup (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK)) = N3.frac (833838738148) 1099511627776 := root129_rup_cert (833838738148 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G034082E2LogUp = N3.frac (208459684537) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (833838738148 : Int) * 274877906944 = (208459684537 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G034082E2LogArgument / pow2z q11EdgeS002G034082E2LogK)) = q11EdgeS002G034082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G034082E2LogY_exact : logCoordinate q11EdgeS002G034082E2LogDown = q11EdgeS002G034082E2LogY := by
  have hBridge1 : q11EdgeS002G034082E2LogDown = N3.frac (833838738147) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((833838738147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-265672889629 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082E2LogDown - (1 : Rat)) = N3.frac (-265672889629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((833838738147 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1933350365923 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082E2LogDown + (1 : Rat)) = N3.frac (1933350365923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-265672889629 : Int) * 1099511627776 * (1933350365923 : Int) = (-265672889629 : Int) * 1099511627776 * (1933350365923 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082E2LogDown - (1 : Rat)) / (q11EdgeS002G034082E2LogDown + (1 : Rat))) = N3.frac (-265672889629) (1933350365923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082E2LogDown = ((q11EdgeS002G034082E2LogDown - (1 : Rat)) / (q11EdgeS002G034082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082E2LogDown = N3.frac (-265672889629) (1933350365923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt23 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-265672889629 : Int) * 1933350365923 = (-265672889629 : Int) * 1933350365923 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082E2LogDown = q11EdgeS002G034082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082E2LogH0 : Rat := ((363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436 : Rat) / 361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255)
def q11EdgeS002G034082E2LogH1 : Rat := ((32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941 : Rat) / 96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095)
def q11EdgeS002G034082E2LogH2 : Rat := ((5240869611660950574859829519231688140739061102595989840362604402507402853536 : Rat) / 25850478629224226485036461498478663152921531920489904357569905571138536004055)
def q11EdgeS002G034082E2LogH3 : Rat := ((1403804395235987545574904915662996967883955933181215 : Rat) / 9682232215028229381932195261609114026734064884841413)
def q11EdgeS002G034082E2LogH4 : Rat := ((41751518770114983337879988 : Rat) / 370046520104045201964550971)
def q11EdgeS002G034082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082E2LogP1 : Rat := ((70582084283822815757641 : Rat) / 3737843637414597999641929)
def q11EdgeS002G034082E2LogP2 : Rat := ((4981830621848667726400072152283828332849884881 : Rat) / 13971475057760792758920916683418634959212214841041)
def q11EdgeS002G034082E2LogP3 : Rat := ((351627988839052095473587422533122722592572435995755285280079646125721 : Rat) / 52223189149947932293002952522179117480649559435333140116302839537653608089)
def q11EdgeS002G034082E2LogP4 : Rat := ((24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161 : Rat) / 195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681)
def q11EdgeS002G034082E2LogP5 : Rat := ((1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201 : Rat) / 729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649)
def q11EdgeS002G034082E2LogP6 : Rat := ((123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841 : Rat) / 2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921)
theorem q11EdgeS002G034082E2LogH6_exact : hsum (q11EdgeS002G034082E2LogY ^ 2) 6 0 = q11EdgeS002G034082E2LogH6 := by
  have hBridge1 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt2 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge6 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge8 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082E2LogH5_exact : hsum (q11EdgeS002G034082E2LogY ^ 2) 5 1 = q11EdgeS002G034082E2LogH5 := by
  have hBridge1 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt2 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge6 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge8 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70582084283822815757641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3737843637414597999641929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH6)) = q11EdgeS002G034082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 5 0 q11EdgeS002G034082E2LogH6 q11EdgeS002G034082E2LogH5 q11EdgeS002G034082E2LogH6_exact hBridge32
theorem q11EdgeS002G034082E2LogH4_exact : hsum (q11EdgeS002G034082E2LogY ^ 2) 4 2 = q11EdgeS002G034082E2LogH4 := by
  have hBridge1 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt2 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge6 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge8 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E2LogH4 = N3.frac (41751518770114983337879988) (370046520104045201964550971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41116280011560577996061219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70582084283822815757641 : Int) * (1 : Int) * (41116280011560577996061219 : Int) = (70582084283822815757641 : Int) * 3737843637414597999641929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH5) = N3.frac (70582084283822815757641) (41116280011560577996061219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41116280011560577996061219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (370046520104045201964550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41116280011560577996061219 + (70582084283822815757641 : Int) * 9) * (370046520104045201964550971 : Int) = (41751518770114983337879988 : Int) * 9 * 41116280011560577996061219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH5)) = N3.frac (41751518770114983337879988) (370046520104045201964550971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (370046520104045201964550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (370046520104045201964550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41751518770114983337879988 : Int) * 370046520104045201964550971 = (41751518770114983337879988 : Int) * 370046520104045201964550971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH5)) = q11EdgeS002G034082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 4 1 q11EdgeS002G034082E2LogH5 q11EdgeS002G034082E2LogH4 q11EdgeS002G034082E2LogH5_exact hBridge32
theorem q11EdgeS002G034082E2LogH3_exact : hsum (q11EdgeS002G034082E2LogY ^ 2) 3 3 = q11EdgeS002G034082E2LogH3 := by
  have hBridge1 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt2 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge6 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge8 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E2LogH3 = N3.frac (1403804395235987545574904915662996967883955933181215) (9682232215028229381932195261609114026734064884841413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E2LogH4 = N3.frac (41751518770114983337879988) (370046520104045201964550971) := rfl
  have hInt19 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (370046520104045201964550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1383176030718318483133170751658444860962009269263059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70582084283822815757641 : Int) * (41751518770114983337879988 : Int) * (1383176030718318483133170751658444860962009269263059 : Int) = (2946909216809866063104880572078872417420951988308 : Int) * 3737843637414597999641929 * 370046520104045201964550971 := rfl
  have hBridge23 : ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH4) = N3.frac (2946909216809866063104880572078872417420951988308) (1383176030718318483133170751658444860962009269263059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1383176030718318483133170751658444860962009269263059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9682232215028229381932195261609114026734064884841413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1383176030718318483133170751658444860962009269263059 + (2946909216809866063104880572078872417420951988308 : Int) * 7) * (9682232215028229381932195261609114026734064884841413 : Int) = (1403804395235987545574904915662996967883955933181215 : Int) * 7 * 1383176030718318483133170751658444860962009269263059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH4)) = N3.frac (1403804395235987545574904915662996967883955933181215) (9682232215028229381932195261609114026734064884841413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9682232215028229381932195261609114026734064884841413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9682232215028229381932195261609114026734064884841413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1403804395235987545574904915662996967883955933181215 : Int) * 9682232215028229381932195261609114026734064884841413 = (1403804395235987545574904915662996967883955933181215 : Int) * 9682232215028229381932195261609114026734064884841413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH4)) = q11EdgeS002G034082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 3 2 q11EdgeS002G034082E2LogH4 q11EdgeS002G034082E2LogH3 q11EdgeS002G034082E2LogH4_exact hBridge32
theorem q11EdgeS002G034082E2LogH2_exact : hsum (q11EdgeS002G034082E2LogY ^ 2) 2 4 = q11EdgeS002G034082E2LogH2 := by
  have hBridge1 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt2 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge6 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge8 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E2LogH2 = N3.frac (5240869611660950574859829519231688140739061102595989840362604402507402853536) (25850478629224226485036461498478663152921531920489904357569905571138536004055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E2LogH3 = N3.frac (1403804395235987545574904915662996967883955933181215) (9682232215028229381932195261609114026734064884841413) := rfl
  have hInt19 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9682232215028229381932195261609114026734064884841413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5170095725844845297007292299695732630584306384097980871513981114227707200811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70582084283822815757641 : Int) * (1403804395235987545574904915662996967883955933181215 : Int) * (5170095725844845297007292299695732630584306384097980871513981114227707200811 : Int) = (14154777163221055570507443907191102030950943699601793769724657655939130545 : Int) * 3737843637414597999641929 * 9682232215028229381932195261609114026734064884841413 := rfl
  have hBridge23 : ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH3) = N3.frac (14154777163221055570507443907191102030950943699601793769724657655939130545) (5170095725844845297007292299695732630584306384097980871513981114227707200811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5170095725844845297007292299695732630584306384097980871513981114227707200811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25850478629224226485036461498478663152921531920489904357569905571138536004055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5170095725844845297007292299695732630584306384097980871513981114227707200811 + (14154777163221055570507443907191102030950943699601793769724657655939130545 : Int) * 5) * (25850478629224226485036461498478663152921531920489904357569905571138536004055 : Int) = (5240869611660950574859829519231688140739061102595989840362604402507402853536 : Int) * 5 * 5170095725844845297007292299695732630584306384097980871513981114227707200811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH3)) = N3.frac (5240869611660950574859829519231688140739061102595989840362604402507402853536) (25850478629224226485036461498478663152921531920489904357569905571138536004055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25850478629224226485036461498478663152921531920489904357569905571138536004055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25850478629224226485036461498478663152921531920489904357569905571138536004055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5240869611660950574859829519231688140739061102595989840362604402507402853536 : Int) * 25850478629224226485036461498478663152921531920489904357569905571138536004055 = (5240869611660950574859829519231688140739061102595989840362604402507402853536 : Int) * 25850478629224226485036461498478663152921531920489904357569905571138536004055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH3)) = q11EdgeS002G034082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 2 3 q11EdgeS002G034082E2LogH3 q11EdgeS002G034082E2LogH2 q11EdgeS002G034082E2LogH3_exact hBridge32
theorem q11EdgeS002G034082E2LogH1_exact : hsum (q11EdgeS002G034082E2LogY ^ 2) 1 5 = q11EdgeS002G034082E2LogH1 := by
  have hBridge1 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt2 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge6 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge8 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E2LogH1 = N3.frac (32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941) (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E2LogH2 = N3.frac (5240869611660950574859829519231688140739061102595989840362604402507402853536) (25850478629224226485036461498478663152921531920489904357569905571138536004055) := rfl
  have hInt19 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25850478629224226485036461498478663152921531920489904357569905571138536004055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70582084283822815757641 : Int) * (5240869611660950574859829519231688140739061102595989840362604402507402853536 : Int) * (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) = (369911500650778963194870286533089926867258694911454710209100571431590659723325747373731429195868576 : Int) * 3737843637414597999641929 * 25850478629224226485036461498478663152921531920489904357569905571138536004055 := rfl
  have hBridge23 : ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH2) = N3.frac (369911500650778963194870286533089926867258694911454710209100571431590659723325747373731429195868576) (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 + (369911500650778963194870286533089926867258694911454710209100571431590659723325747373731429195868576 : Int) * 3) * (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) = (32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941 : Int) * 3 * 96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH2)) = N3.frac (32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941) (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941 : Int) * 96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 = (32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941 : Int) * 96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH2)) = q11EdgeS002G034082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 1 4 q11EdgeS002G034082E2LogH2 q11EdgeS002G034082E2LogH1 q11EdgeS002G034082E2LogH2_exact hBridge32
theorem q11EdgeS002G034082E2LogH0_exact : hsum (q11EdgeS002G034082E2LogY ^ 2) 0 6 = q11EdgeS002G034082E2LogH0 := by
  have hBridge1 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt2 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge6 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge8 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082E2LogH0 = N3.frac (363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436) (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082E2LogH1 = N3.frac (32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941) (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095) := rfl
  have hInt19 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70582084283822815757641 : Int) * (32578260523440050277462607767893808296546216038227716984550017848867942264728615427534080817359875941 : Int) * (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) = (2299441530085783231896843523063144806458256833963270556503245973007479703893629381176813892200087669050170426170747682815181 : Int) * 3737843637414597999641929 * 96625047068367813942803212444082155109036872029948786823022751832309054815015869040481048164492022095 := rfl
  have hBridge23 : ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH1) = N3.frac (2299441530085783231896843523063144806458256833963270556503245973007479703893629381176813892200087669050170426170747682815181) (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 + (2299441530085783231896843523063144806458256833963270556503245973007479703893629381176813892200087669050170426170747682815181 : Int) * 1) * (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) = (363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436 : Int) * 1 * 361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH1)) = N3.frac (363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436) (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436 : Int) * 361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 = (363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436 : Int) * 361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082E2LogY ^ 2) * q11EdgeS002G034082E2LogH1)) = q11EdgeS002G034082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 0 5 q11EdgeS002G034082E2LogH1 q11EdgeS002G034082E2LogH0 q11EdgeS002G034082E2LogH1_exact hBridge32
theorem q11EdgeS002G034082E2LogP0_exact : (q11EdgeS002G034082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082E2LogP0 := by
  have hBridge1 : q11EdgeS002G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082E2LogP1_exact : (q11EdgeS002G034082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082E2LogP1 := by
  have hBridge1 : q11EdgeS002G034082E2LogP1 = N3.frac (70582084283822815757641) (3737843637414597999641929) := rfl
  have hBridge2 : q11EdgeS002G034082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt4 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge8 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge10 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (70582084283822815757641 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1 * 3737843637414597999641929 := rfl
  have hBridge15 : (q11EdgeS002G034082E2LogP0 * (q11EdgeS002G034082E2LogY ^ 2)) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70582084283822815757641 : Int) * 3737843637414597999641929 = (70582084283822815757641 : Int) * 3737843637414597999641929 := rfl
  have hBridge19 : (q11EdgeS002G034082E2LogP0 * (q11EdgeS002G034082E2LogY ^ 2)) = q11EdgeS002G034082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 0 q11EdgeS002G034082E2LogP0 q11EdgeS002G034082E2LogP1 q11EdgeS002G034082E2LogP0_exact hBridge19
theorem q11EdgeS002G034082E2LogP2_exact : (q11EdgeS002G034082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082E2LogP2 := by
  have hBridge1 : q11EdgeS002G034082E2LogP2 = N3.frac (4981830621848667726400072152283828332849884881) (13971475057760792758920916683418634959212214841041) := rfl
  have hBridge2 : q11EdgeS002G034082E2LogP1 = N3.frac (70582084283822815757641) (3737843637414597999641929) := rfl
  have hBridge3 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt4 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge8 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge10 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge9.trans hBridge8
  have hInt11 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13971475057760792758920916683418634959212214841041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70582084283822815757641 : Int) * (70582084283822815757641 : Int) * (13971475057760792758920916683418634959212214841041 : Int) = (4981830621848667726400072152283828332849884881 : Int) * 3737843637414597999641929 * 3737843637414597999641929 := rfl
  have hBridge15 : (q11EdgeS002G034082E2LogP1 * (q11EdgeS002G034082E2LogY ^ 2)) = N3.frac (4981830621848667726400072152283828332849884881) (13971475057760792758920916683418634959212214841041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13971475057760792758920916683418634959212214841041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13971475057760792758920916683418634959212214841041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4981830621848667726400072152283828332849884881 : Int) * 13971475057760792758920916683418634959212214841041 = (4981830621848667726400072152283828332849884881 : Int) * 13971475057760792758920916683418634959212214841041 := rfl
  have hBridge19 : (q11EdgeS002G034082E2LogP1 * (q11EdgeS002G034082E2LogY ^ 2)) = q11EdgeS002G034082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 1 q11EdgeS002G034082E2LogP1 q11EdgeS002G034082E2LogP2 q11EdgeS002G034082E2LogP1_exact hBridge19
theorem q11EdgeS002G034082E2LogP3_exact : (q11EdgeS002G034082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082E2LogP3 := by
  have hBridge1 : q11EdgeS002G034082E2LogP3 = N3.frac (351627988839052095473587422533122722592572435995755285280079646125721) (52223189149947932293002952522179117480649559435333140116302839537653608089) := rfl
  have hBridge2 : q11EdgeS002G034082E2LogP2 = N3.frac (4981830621848667726400072152283828332849884881) (13971475057760792758920916683418634959212214841041) := rfl
  have hBridge3 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt4 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge8 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge10 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge9.trans hBridge8
  have hInt11 : (13971475057760792758920916683418634959212214841041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52223189149947932293002952522179117480649559435333140116302839537653608089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4981830621848667726400072152283828332849884881 : Int) * (70582084283822815757641 : Int) * (52223189149947932293002952522179117480649559435333140116302839537653608089 : Int) = (351627988839052095473587422533122722592572435995755285280079646125721 : Int) * 13971475057760792758920916683418634959212214841041 * 3737843637414597999641929 := rfl
  have hBridge15 : (q11EdgeS002G034082E2LogP2 * (q11EdgeS002G034082E2LogY ^ 2)) = N3.frac (351627988839052095473587422533122722592572435995755285280079646125721) (52223189149947932293002952522179117480649559435333140116302839537653608089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52223189149947932293002952522179117480649559435333140116302839537653608089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52223189149947932293002952522179117480649559435333140116302839537653608089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (351627988839052095473587422533122722592572435995755285280079646125721 : Int) * 52223189149947932293002952522179117480649559435333140116302839537653608089 = (351627988839052095473587422533122722592572435995755285280079646125721 : Int) * 52223189149947932293002952522179117480649559435333140116302839537653608089 := rfl
  have hBridge19 : (q11EdgeS002G034082E2LogP2 * (q11EdgeS002G034082E2LogY ^ 2)) = q11EdgeS002G034082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 2 q11EdgeS002G034082E2LogP2 q11EdgeS002G034082E2LogP3 q11EdgeS002G034082E2LogP2_exact hBridge19
theorem q11EdgeS002G034082E2LogP4_exact : (q11EdgeS002G034082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082E2LogP4 := by
  have hBridge1 : q11EdgeS002G034082E2LogP4 = N3.frac (24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161) (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681) := rfl
  have hBridge2 : q11EdgeS002G034082E2LogP3 = N3.frac (351627988839052095473587422533122722592572435995755285280079646125721) (52223189149947932293002952522179117480649559435333140116302839537653608089) := rfl
  have hBridge3 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt4 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge8 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge10 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge9.trans hBridge8
  have hInt11 : (52223189149947932293002952522179117480649559435333140116302839537653608089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (351627988839052095473587422533122722592572435995755285280079646125721 : Int) * (70582084283822815757641 : Int) * (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 : Int) = (24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161 : Int) * 52223189149947932293002952522179117480649559435333140116302839537653608089 * 3737843637414597999641929 := rfl
  have hBridge15 : (q11EdgeS002G034082E2LogP3 * (q11EdgeS002G034082E2LogY ^ 2)) = N3.frac (24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161) (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161 : Int) * 195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 = (24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161 : Int) * 195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 := rfl
  have hBridge19 : (q11EdgeS002G034082E2LogP3 * (q11EdgeS002G034082E2LogY ^ 2)) = q11EdgeS002G034082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 3 q11EdgeS002G034082E2LogP3 q11EdgeS002G034082E2LogP4 q11EdgeS002G034082E2LogP3_exact hBridge19
theorem q11EdgeS002G034082E2LogP5_exact : (q11EdgeS002G034082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082E2LogP5 := by
  have hBridge1 : q11EdgeS002G034082E2LogP5 = N3.frac (1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201) (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649) := rfl
  have hBridge2 : q11EdgeS002G034082E2LogP4 = N3.frac (24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161) (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681) := rfl
  have hBridge3 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt4 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge8 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge10 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge9.trans hBridge8
  have hInt11 : (195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24818636344789083374588895999546969866987215715642662732564311209116212865054801294952384161 : Int) * (70582084283822815757641 : Int) * (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 : Int) = (1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201 : Int) * 195202115289631947359198408977943747695023983898886438026308589560220312757607816243396056897963681 * 3737843637414597999641929 := rfl
  have hBridge15 : (q11EdgeS002G034082E2LogP4 * (q11EdgeS002G034082E2LogY ^ 2)) = N3.frac (1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201) (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201 : Int) * 729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 = (1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201 : Int) * 729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 := rfl
  have hBridge19 : (q11EdgeS002G034082E2LogP4 * (q11EdgeS002G034082E2LogY ^ 2)) = q11EdgeS002G034082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 4 q11EdgeS002G034082E2LogP4 q11EdgeS002G034082E2LogP5 q11EdgeS002G034082E2LogP4_exact hBridge19
theorem q11EdgeS002G034082E2LogP6_exact : (q11EdgeS002G034082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082E2LogP6 := by
  have hBridge1 : q11EdgeS002G034082E2LogP6 = N3.frac (123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841) (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921) := rfl
  have hBridge2 : q11EdgeS002G034082E2LogP5 = N3.frac (1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201) (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649) := rfl
  have hBridge3 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hInt4 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge8 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge10 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge9.trans hBridge8
  have hInt11 : (729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1751751082297451295671201606455154036437725952928863465393524922031199713473353155888723418943987195445452503124201 : Int) * (70582084283822815757641 : Int) * (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 : Int) = (123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841 : Int) * 729634984645221593033453335906085851608360803184563381757837986580287447223144177543104232336393633310640673725727246780649 * 3737843637414597999641929 := rfl
  have hBridge15 : (q11EdgeS002G034082E2LogP5 * (q11EdgeS002G034082E2LogY ^ 2)) = N3.frac (123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841) (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841 : Int) * 2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 = (123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841 : Int) * 2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 := rfl
  have hBridge19 : (q11EdgeS002G034082E2LogP5 * (q11EdgeS002G034082E2LogY ^ 2)) = q11EdgeS002G034082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2LogY ^ 2) 5 q11EdgeS002G034082E2LogP5 q11EdgeS002G034082E2LogP6 q11EdgeS002G034082E2LogP5_exact hBridge19
def q11EdgeS002G034082E2LogPositive : QI := ⟨((-457087798097 : Rat) / 274877906944), ((-914175596179 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082E2LogPositive_exact : logPos q11EdgeS002G034082E2LogArgument q11EdgeS002G034082E2LogK = q11EdgeS002G034082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082E2LogArgument q11EdgeS002G034082E2LogK q11EdgeS002G034082E2LogDown q11EdgeS002G034082E2LogUp q11EdgeS002G034082E2LogY q11EdgeS002G034082E2LogH0 q11EdgeS002G034082E2LogP6 q11EdgeS002G034082E2LogPositive
    q11EdgeS002G034082E2LogDown_exact q11EdgeS002G034082E2LogUp_exact q11EdgeS002G034082E2LogY_exact q11EdgeS002G034082E2LogH0_exact q11EdgeS002G034082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E2LogDown = N3.frac (833838738147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082E2LogUp = N3.frac (208459684537) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G034082E2LogY = N3.frac (-265672889629) (1933350365923) := rfl
  have hBridge7 : q11EdgeS002G034082E2LogH0 = N3.frac (363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436) (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255) := rfl
  have hBridge8 : q11EdgeS002G034082E2LogP6 = N3.frac (123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841) (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (833838738147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833838738146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1933350365923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1933350365922 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-265672889629 : Int) * 1 < (0 : Int) * 1933350365923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265672889628 rfl
  have hBridge16 : q11EdgeS002G034082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082E2LogY) = N3.frac (265672889629) (1933350365923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-265672889629) (1933350365923))
  have hInt18 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-265672889629 : Int) * (363468758929470471783456244796575641352596854410322144526633049330249766079349997265013408898714936157817303920405734839236436 : Int) * (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 : Int) = (-96563795474658816845540729711991445922218352374286096981158768565699158474602219879449359245553339673789577909992301792843101720063322244 : Int) * 1933350365923 * 361169317399384688551559401273512496546138597576358873970129803357242286375456367883836595006514848488767133494234987156421255 := rfl
  have hBridge22 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0) = N3.frac (-96563795474658816845540729711991445922218352374286096981158768565699158474602219879449359245553339673789577909992301792843101720063322244) (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-96563795474658816845540729711991445922218352374286096981158768565699158474602219879449359245553339673789577909992301792843101720063322244 : Int) * (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 : Int) = (-193127590949317633691081459423982891844436704748572193962317537131398316949204439758898718491106679347579155819984603585686203440126644488 : Int) * 1 * 698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) = N3.frac (-193127590949317633691081459423982891844436704748572193962317537131398316949204439758898718491106679347579155819984603585686203440126644488) (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5272751989975517141990326592758580614596485189416141423582919635453140313295636503285559945230015385470390649291046763630667504959500009803657834656505753228083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265672889629 : Int) * (123642242534996545021131323973473675913035480175262398618479521304521959724918380168443673317807761425650418980947528544879102365337769841 : Int) * (5272751989975517141990326592758580614596485189416141423582919635453140313295636503285559945230015385470390649291046763630667504959500009803657834656505753228083 : Int) = (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989 : Int) * 1933350365923 * 2727261484991239439077775533194571175130947356647524678434192840808955143124805992514121471272736055518656738685502869948742247759531633120006231921 := rfl
  have hBridge32 : ((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) = N3.frac (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989) (5272751989975517141990326592758580614596485189416141423582919635453140313295636503285559945230015385470390649291046763630667504959500009803657834656505753228083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1933350365923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-265672889629 : Int) * (-265672889629 : Int) * (3737843637414597999641929 : Int) = (70582084283822815757641 : Int) * 1933350365923 * 1933350365923 := rfl
  have hBridge37 : (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) = N3.frac (70582084283822815757641) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082E2LogY ^ 2) = (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogY) := pow_two q11EdgeS002G034082E2LogY
  have hBridge39 : (q11EdgeS002G034082E2LogY ^ 2) = N3.frac (70582084283822815757641) (3737843637414597999641929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3737843637414597999641929 - (70582084283822815757641 : Int) * 1) * (3737843637414597999641929 : Int) = (3667261553130775183884288 : Int) * 1 * 3737843637414597999641929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2)) = N3.frac (3667261553130775183884288) (3737843637414597999641929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5272751989975517141990326592758580614596485189416141423582919635453140313295636503285559945230015385470390649291046763630667504959500009803657834656505753228083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3737843637414597999641929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5173186074045025104698971369885934850802216444064879100592644892005331586248511525492625525355661471435063215772131814946415885732686022912793959308102022987776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3667261553130775183884288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989 : Int) * 3737843637414597999641929 * (5173186074045025104698971369885934850802216444064879100592644892005331586248511525492625525355661471435063215772131814946415885732686022912793959308102022987776 : Int) = (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989 : Int) * 5272751989975517141990326592758580614596485189416141423582919635453140313295636503285559945230015385470390649291046763630667504959500009803657834656505753228083 * (3667261553130775183884288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))) = N3.frac (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989) (5173186074045025104698971369885934850802216444064879100592644892005331586248511525492625525355661471435063215772131814946415885732686022912793959308102022987776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5173186074045025104698971369885934850802216444064879100592644892005331586248511525492625525355661471435063215772131814946415885732686022912793959308102022987776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989 : Int) * (2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 : Int) = (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989 : Int) * 1 * 5173186074045025104698971369885934850802216444064879100592644892005331586248511525492625525355661471435063215772131814946415885732686022912793959308102022987776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2)))) = N3.frac (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989) (2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G034082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G034082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G034082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G034082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((208459684537 : Int) * 1099511627776 - (833838738147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G034082E2LogUp - q11EdgeS002G034082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (833838738147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (833838738147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (833838738147 : Int) = (1 : Int) * 1099511627776 * (833838738147 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082E2LogUp - q11EdgeS002G034082E2LogDown) / q11EdgeS002G034082E2LogDown) = N3.frac (1) (833838738147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (47420872345412730126407237557287736132353650737261391755432578176715539540611355650349067315760230154821412811244541637008812285882955210033944626990935210721280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-193127590949317633691081459423982891844436704748572193962317537131398316949204439758898718491106679347579155819984603585686203440126644488 : Int) * 2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 - (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989 : Int) * 698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365) * (47420872345412730126407237557287736132353650737261391755432578176715539540611355650349067315760230154821412811244541637008812285882955210033944626990935210721280 : Int) = (-13115729429068880255105637925290976269740918215106050419246378645901930314400798937445314832056211175427736527947279209906245995226860151134727170896428137133401 : Int) * 698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 * 2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) = N3.frac (-13115729429068880255105637925290976269740918215106050419246378645901930314400798937445314832056211175427736527947279209906245995226860151134727170896428137133401) (47420872345412730126407237557287736132353650737261391755432578176715539540611355650349067315760230154821412811244541637008812285882955210033944626990935210721280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (47420872345412730126407237557287736132353650737261391755432578176715539540611355650349067315760230154821412811244541637008812285882955210033944626990935210721280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4522406801739953053131793742874883282885899614072932410758264367744020418225417676005274516654990210992947846531347430897599438274665375712770903300374528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13115729429068880255105637925290976269740918215106050419246378645901930314400798937445314832056211175427736527947279209906245995226860151134727170896428137133401 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 47420872345412730126407237557287736132353650737261391755432578176715539540611355650349067315760230154821412811244541637008812285882955210033944626990935210721280) * (4522406801739953053131793742874883282885899614072932410758264367744020418225417676005274516654990210992947846531347430897599438274665375712770903300374528000000000000000000000 : Int) = (-7520200477685996053523378324626312593514558942466389349070408705656412548361227642970203124636960943891595218590552515442390244545180878616354224460186957909465657966407425033 : Int) * 47420872345412730126407237557287736132353650737261391755432578176715539540611355650349067315760230154821412811244541637008812285882955210033944626990935210721280 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) + ((q11EdgeS002G034082E2LogK : Rat) * L2.hi)) = N3.frac (-7520200477685996053523378324626312593514558942466389349070408705656412548361227642970203124636960943891595218590552515442390244545180878616354224460186957909465657966407425033) (4522406801739953053131793742874883282885899614072932410758264367744020418225417676005274516654990210992947846531347430897599438274665375712770903300374528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-193127590949317633691081459423982891844436704748572193962317537131398316949204439758898718491106679347579155819984603585686203440126644488 : Int) * 2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 + (32848391854482186275295351706719313624580790926963504804281111943333016704605024015524398450065273641476387451462879404943992735854974162272997878989 : Int) * 698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365) * (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 : Int) = (-39347188283593317661323873285590440121483630146614264255773150409234868629435764974829391854460949696776029483279435010057821251136741252460134354839254644711413 : Int) * 698266831954260518346200757304416177404990331276927469924118695092532408256157726214335986112983836894690841096215002029816238593384893365 * 2586593037022512552349485684942967425401108222032439550296322446002665793124255762746312762677830735717531607886065907473207942866343011456396979654051011493888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) = N3.frac (-39347188283593317661323873285590440121483630146614264255773150409234868629435764974829391854460949696776029483279435010057821251136741252460134354839254644711413) (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (833838738147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39347188283593317661323873285590440121483630146614264255773150409234868629435764974829391854460949696776029483279435010057821251136741252460134354839254644711413 : Int) * 833838738147 + (1 : Int) * 142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840) * (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 : Int) = (-39347188283422705994429646700322617742334949579242729031166964629881944845070559790130778218210877806474238152267777318549826159333569164330807640019379237576693 : Int) * 142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 * 833838738147 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) + ((q11EdgeS002G034082E2LogUp - q11EdgeS002G034082E2LogDown) / q11EdgeS002G034082E2LogDown)) = N3.frac (-39347188283422705994429646700322617742334949579242729031166964629881944845070559790130778218210877806474238152267777318549826159333569164330807640019379237576693) (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13567220405219859159395381228624649848657698842218797232274793103232061254676253028015823549964970632978843539594042292692798314823996127138312709901123584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39347188283422705994429646700322617742334949579242729031166964629881944845070559790130778218210877806474238152267777318549826159333569164330807640019379237576693 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840) * (13567220405219859159395381228624649848657698842218797232274793103232061254676253028015823549964970632978843539594042292692798314823996127138312709901123584000000000000000000000 : Int) = (-22560601432697124019947825068862726514250508903336520357070855441667932403626274739970040496194682589278329334487494863593840931769537831343196932949232776853805750395923934181 : Int) * 142262617036238190379221712671863208397060952211784175266297734530146618621834066951047201947280690464464238433733624911026436857648865630101833880972805632163840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) + ((q11EdgeS002G034082E2LogUp - q11EdgeS002G034082E2LogDown) / q11EdgeS002G034082E2LogDown)) + ((q11EdgeS002G034082E2LogK : Rat) * L2.lo)) = N3.frac (-22560601432697124019947825068862726514250508903336520357070855441667932403626274739970040496194682589278329334487494863593840931769537831343196932949232776853805750395923934181) (13567220405219859159395381228624649848657698842218797232274793103232061254676253028015823549964970632978843539594042292692798314823996127138312709901123584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4522406801739953053131793742874883282885899614072932410758264367744020418225417676005274516654990210992947846531347430897599438274665375712770903300374528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1828351192388 : Int) * 4522406801739953053131793742874883282885899614072932410758264367744020418225417676005274516654990210992947846531347430897599438274665375712770903300374528000000000000000000000 ≤ (-7520200477685996053523378324626312593514558942466389349070408705656412548361227642970203124636960943891595218590552515442390244545180878616354224460186957909465657966407425033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2462391183254485718017622744961549556398113039809907600229237598215127925719718068475381007438637786888972392652491564188912512325192497877375799460509234984510175153479483392 rfl
  have hInt115 : (-7520200477685996053523378324626312593514558942466389349070408705656412548361227642970203124636960943891595218590552515442390244545180878616354224460186957909465657966407425033 : Int) * 1099511627776 < ((-1828351192388 : Int)+1) * 4522406801739953053131793742874883282885899614072932410758264367744020418225417676005274516654990210992947846531347430897599438274665375712770903300374528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2060015618485467335114170997913333726487786574263024810529026769528892492505699607529893509216352424103975453878855866708686925949472877835395103839865293015489824846520516607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) + ((q11EdgeS002G034082E2LogK : Rat) * L2.hi))) = N3.frac (-1828351192388) 1099511627776 := root129_rdn_cert (-1828351192388 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13567220405219859159395381228624649848657698842218797232274793103232061254676253028015823549964970632978843539594042292692798314823996127138312709901123584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1828351192358 : Int)-1) * 13567220405219859159395381228624649848657698842218797232274793103232061254676253028015823549964970632978843539594042292692798314823996127138312709901123584000000000000000000000 < (-22560601432697124019947825068862726514250508903336520357070855441667932403626274739970040496194682589278329334487494863593840931769537831343196932949232776853805750395923934181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10712100460010870817089209675081068871953593481730030197273198093191203787664864054152081956225221953515000471048747582818091247160789408382110951354958057668518653170804588543 rfl
  have hInt119 : (-22560601432697124019947825068862726514250508903336520357070855441667932403626274739970040496194682589278329334487494863593840931769537831343196932949232776853805750395923934181 : Int) * 1099511627776 ≤ (-1828351192358 : Int) * 13567220405219859159395381228624649848657698842218797232274793103232061254676253028015823549964970632978843539594042292692798314823996127138312709901123584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2855119945208988342306171553543580976704105360488767035001595010040857467011388973863741593739748679463843068545294709874707067663206718756201758546165526331481346829195411456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) + ((q11EdgeS002G034082E2LogUp - q11EdgeS002G034082E2LogDown) / q11EdgeS002G034082E2LogDown)) + ((q11EdgeS002G034082E2LogK : Rat) * L2.lo))) = N3.frac (-1828351192358) 1099511627776 := root129_rup_cert (-1828351192358 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082E2LogPositive.lo = N3.frac (-457087798097) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G034082E2LogPositive.hi = N3.frac (-914175596179) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1828351192388 : Int) * 274877906944 = (-457087798097 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) + ((q11EdgeS002G034082E2LogK : Rat) * L2.hi))) = q11EdgeS002G034082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1828351192358 : Int) * 549755813888 = (-914175596179 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082E2LogY * q11EdgeS002G034082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082E2LogY) * q11EdgeS002G034082E2LogP6) / ((1 : Rat) - (q11EdgeS002G034082E2LogY ^ 2))))) + ((q11EdgeS002G034082E2LogUp - q11EdgeS002G034082E2LogDown) / q11EdgeS002G034082E2LogDown)) + ((q11EdgeS002G034082E2LogK : Rat) * L2.lo))) = q11EdgeS002G034082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082E2LogValue : QI := ⟨((-457087798097 : Rat) / 274877906944), ((-914175596179 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082E2LogValue_exact : logI q11EdgeS002G034082E2LogArgument = q11EdgeS002G034082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082E2LogArgument q11EdgeS002G034082E2LogK q11EdgeS002G034082E2LogPositive q11EdgeS002G034082E2LogValue q11EdgeS002G034082E2LogK_exact q11EdgeS002G034082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E2LogArgument = N3.frac (18803116930327427684653458906064642135921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (18803116930327427684653458906064642135921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18803116930327427684653458906064642135920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082E2LogPositive.lo = N3.frac (-457087798097) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G034082E2LogPositive.hi = N3.frac (-914175596179) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G034082E2LogValue.lo = N3.frac (-457087798097) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G034082E2LogValue.hi = N3.frac (-914175596179) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-457087798097 : Int) * 274877906944 = (-457087798097 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G034082E2LogPositive.lo = q11EdgeS002G034082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-914175596179 : Int) * 549755813888 = (-914175596179 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G034082E2LogPositive.hi = q11EdgeS002G034082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082E2AtanMagnitude : Rat := ((121790971867467755161 : Rat) / 63008539912500000000)
def q11EdgeS002G034082E2AtanReduced : Rat := ((63008539912500000000 : Rat) / 121790971867467755161)
def q11EdgeS002G034082E2AtanRatio : Rat := ((4226107957532244839 : Rat) / 306590483647435510322)
def q11EdgeS002G034082E2AtanDown : Rat := ((7577950209 : Rat) / 549755813888)
def q11EdgeS002G034082E2AtanUp : Rat := ((15155900419 : Rat) / 1099511627776)
def q11EdgeS002G034082E2AtanIndex : Nat := 2
theorem q11EdgeS002G034082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082E2AtanArgument = q11EdgeS002G034082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082E2AtanArgument = N3.frac (121790971867467755161) (63008539912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (0 : Int) * 63008539912500000000 ≤ (121790971867467755161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121790971867467755161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082E2AtanMagnitude = N3.frac (121790971867467755161) (63008539912500000000) := rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (121790971867467755161 : Int) * 63008539912500000000 = (121790971867467755161 : Int) * 63008539912500000000 := rfl
  have hBridge11 : q11EdgeS002G034082E2AtanArgument = q11EdgeS002G034082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082E2AtanMagnitude = q11EdgeS002G034082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G034082E2AtanMagnitude = N3.frac (121790971867467755161) (63008539912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (1 : Int) * 63008539912500000000 < (121790971867467755161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58782431954967755160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63008539912500000000 * (121790971867467755161 : Int) = (63008539912500000000 : Int) * 1 * (121790971867467755161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082E2AtanMagnitude) = N3.frac (63008539912500000000) (121790971867467755161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082E2AtanReduced = N3.frac (63008539912500000000) (121790971867467755161) := rfl
  have hInt14 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63008539912500000000 : Int) * 121790971867467755161 = (63008539912500000000 : Int) * 121790971867467755161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082E2AtanMagnitude) = q11EdgeS002G034082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082E2AtanIndex_exact : atIdx q11EdgeS002G034082E2AtanReduced = q11EdgeS002G034082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G034082E2AtanReduced = N3.frac (63008539912500000000) (121790971867467755161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (121790971867467755161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121790971867467755160 rfl
  have hInt12 : (1 : Int) * 121790971867467755161 ≤ (63008539912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382277347432532244839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G034082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (121790971867467755161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121790971867467755160 rfl
  have hInt24 : (3 : Int) * 121790971867467755161 ≤ (63008539912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138695403697596734517 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G034082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (121790971867467755161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121790971867467755160 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (63008539912500000000 : Int) * 8 < (5 : Int) * 121790971867467755161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104886540037338775804 rfl
  have hBridge37 : q11EdgeS002G034082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G034082E2AtanIndex]
theorem q11EdgeS002G034082E2AtanRatio_exact : (q11EdgeS002G034082E2AtanReduced - (q11EdgeS002G034082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082E2AtanReduced * ((q11EdgeS002G034082E2AtanIndex : Rat) / 4)) = q11EdgeS002G034082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G034082E2AtanReduced = N3.frac (63008539912500000000) (121790971867467755161) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G034082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G034082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G034082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243581943734935510322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63008539912500000000 : Int) * 2 - (1 : Int) * 121790971867467755161) * (243581943734935510322 : Int) = (4226107957532244839 : Int) * 121790971867467755161 * 2 := rfl
  have hBridge16 : (q11EdgeS002G034082E2AtanReduced - ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (4226107957532244839) (243581943734935510322) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63008539912500000000 : Int) * (1 : Int) * (121790971867467755161 : Int) = (31504269956250000000 : Int) * 121790971867467755161 * 2 := rfl
  have hBridge22 : (q11EdgeS002G034082E2AtanReduced * ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (31504269956250000000) (121790971867467755161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 121790971867467755161 + (31504269956250000000 : Int) * 1) * (121790971867467755161 : Int) = (153295241823717755161 : Int) * 1 * 121790971867467755161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082E2AtanReduced * ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (153295241823717755161) (121790971867467755161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (243581943734935510322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (121790971867467755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306590483647435510322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153295241823717755161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4226107957532244839 : Int) * 121790971867467755161 * (306590483647435510322 : Int) = (4226107957532244839 : Int) * 243581943734935510322 * (153295241823717755161 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082E2AtanReduced - ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082E2AtanReduced * ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4226107957532244839) (306590483647435510322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082E2AtanRatio = N3.frac (4226107957532244839) (306590483647435510322) := rfl
  have hInt35 : (306590483647435510322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (306590483647435510322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4226107957532244839 : Int) * 306590483647435510322 = (4226107957532244839 : Int) * 306590483647435510322 := rfl
  have hBridge38 : ((q11EdgeS002G034082E2AtanReduced - ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082E2AtanReduced * ((q11EdgeS002G034082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082E2AtanDown_exact : rdn q11EdgeS002G034082E2AtanRatio = q11EdgeS002G034082E2AtanDown := by
  have hBridge1 : q11EdgeS002G034082E2AtanRatio = N3.frac (4226107957532244839) (306590483647435510322) := rfl
  have hInt2 : 0 < (306590483647435510322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15155900418 : Int) * 306590483647435510322 ≤ (4226107957532244839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276395187419021933468 rfl
  have hInt4 : (4226107957532244839 : Int) * 1099511627776 < ((15155900418 : Int)+1) * 306590483647435510322 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30195296228413576853 rfl
  have hBridge5 : (rdn q11EdgeS002G034082E2AtanRatio) = N3.frac (15155900418) 1099511627776 := root129_rdn_cert (15155900418 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15155900418 : Int) * 549755813888 = (7577950209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082E2AtanRatio) = q11EdgeS002G034082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082E2AtanUp_exact : rup q11EdgeS002G034082E2AtanRatio = q11EdgeS002G034082E2AtanUp := by
  have hBridge1 : q11EdgeS002G034082E2AtanRatio = N3.frac (4226107957532244839) (306590483647435510322) := rfl
  have hInt2 : 0 < (306590483647435510322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15155900419 : Int)-1) * 306590483647435510322 < (4226107957532244839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276395187419021933467 rfl
  have hInt4 : (4226107957532244839 : Int) * 1099511627776 ≤ (15155900419 : Int) * 306590483647435510322 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30195296228413576854 rfl
  have hBridge5 : (rup q11EdgeS002G034082E2AtanRatio) = N3.frac (15155900419) 1099511627776 := root129_rup_cert (15155900419 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082E2AtanUp = N3.frac (15155900419) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15155900419 : Int) * 1099511627776 = (15155900419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082E2AtanRatio) = q11EdgeS002G034082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082E2AtanH0 : Rat := ((970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G034082E2AtanH1 : Rat := ((3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G034082E2AtanH2 : Rat := ((2125449417645389594541769198279319776769742116805846562359899504330395613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G034082E2AtanH3 : Rat := ((1004633910743677614638726548351605106858213351431 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G034082E2AtanH4 : Rat := ((3324029175975899482148855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G034082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082E2AtanP1 : Rat := ((57425329370083143681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G034082E2AtanP2 : Rat := ((3297668453262533703432925334811690229761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G034082E2AtanP3 : Rat := ((189369697081933629294283460565668814119370802748104065290241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G034082E2AtanP4 : Rat := ((10874617227642911432388955301664154324311022892403966354272476359437464970117121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G034082E2AtanP5 : Rat := ((624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G034082E2AtanP6 : Rat := ((35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G034082E2AtanH6_exact : hsum (-q11EdgeS002G034082E2AtanDown ^ 2) 6 0 = q11EdgeS002G034082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge8 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (-57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082E2AtanH5_exact : hsum (-q11EdgeS002G034082E2AtanDown ^ 2) 5 1 = q11EdgeS002G034082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge8 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (-57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-57425329370083143681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH6)) = q11EdgeS002G034082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E2AtanDown ^ 2) 5 0 q11EdgeS002G034082E2AtanH6 q11EdgeS002G034082E2AtanH5 q11EdgeS002G034082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c8e14455ca4cead : q11EdgeS002G034082E2AtanH4 = N3.frac (3324029175975899482148855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanH4_exact : hsum (-q11EdgeS002G034082E2AtanDown ^ 2) 4 2 = q11EdgeS002G034082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge8 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (-57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E2AtanH4 = N3.frac (3324029175975899482148855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c8e14455ca4cead
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-57425329370083143681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-57425329370083143681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH5) = N3.frac (-57425329370083143681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-57425329370083143681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324029175975899482148855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH5)) = N3.frac (3324029175975899482148855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324029175975899482148855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324029175975899482148855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH5)) = q11EdgeS002G034082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E2AtanDown ^ 2) 4 1 q11EdgeS002G034082E2AtanH5 q11EdgeS002G034082E2AtanH4 q11EdgeS002G034082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d991f60a1e1c135b : q11EdgeS002G034082E2AtanH3 = N3.frac (1004633910743677614638726548351605106858213351431) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanH3_exact : hsum (-q11EdgeS002G034082E2AtanDown ^ 2) 3 3 = q11EdgeS002G034082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge8 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (-57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E2AtanH3 = N3.frac (1004633910743677614638726548351605106858213351431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d991f60a1e1c135b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E2AtanH4 = N3.frac (3324029175975899482148855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c8e14455ca4cead
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-57425329370083143681 : Int) * (3324029175975899482148855 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-21209274474020232329539162977067022177181695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH4) = N3.frac (-21209274474020232329539162977067022177181695) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-21209274474020232329539162977067022177181695 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004633910743677614638726548351605106858213351431 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH4)) = N3.frac (1004633910743677614638726548351605106858213351431) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004633910743677614638726548351605106858213351431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004633910743677614638726548351605106858213351431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH4)) = q11EdgeS002G034082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E2AtanDown ^ 2) 3 2 q11EdgeS002G034082E2AtanH4 q11EdgeS002G034082E2AtanH3 q11EdgeS002G034082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ffd60220428f0d3d : q11EdgeS002G034082E2AtanH2 = N3.frac (2125449417645389594541769198279319776769742116805846562359899504330395613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanH2_exact : hsum (-q11EdgeS002G034082E2AtanDown ^ 2) 2 4 = q11EdgeS002G034082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge8 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (-57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E2AtanH2 = N3.frac (2125449417645389594541769198279319776769742116805846562359899504330395613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffd60220428f0d3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E2AtanH3 = N3.frac (1004633910743677614638726548351605106858213351431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d991f60a1e1c135b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-57425329370083143681 : Int) * (1004633910743677614638726548351605106858213351431 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-57691433220810397627121460400812517039889324526499326031591319957511 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH3) = N3.frac (-57691433220810397627121460400812517039889324526499326031591319957511) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-57691433220810397627121460400812517039889324526499326031591319957511 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125449417645389594541769198279319776769742116805846562359899504330395613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH3)) = N3.frac (2125449417645389594541769198279319776769742116805846562359899504330395613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125449417645389594541769198279319776769742116805846562359899504330395613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125449417645389594541769198279319776769742116805846562359899504330395613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH3)) = q11EdgeS002G034082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E2AtanDown ^ 2) 2 3 q11EdgeS002G034082E2AtanH3 q11EdgeS002G034082E2AtanH2 q11EdgeS002G034082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f24fbe7d54ecc5a : q11EdgeS002G034082E2AtanH1 = N3.frac (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanH1_exact : hsum (-q11EdgeS002G034082E2AtanDown ^ 2) 1 5 = q11EdgeS002G034082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge8 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (-57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E2AtanH1 = N3.frac (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f24fbe7d54ecc5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E2AtanH2 = N3.frac (2125449417645389594541769198279319776769742116805846562359899504330395613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffd60220428f0d3d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-57425329370083143681 : Int) * (2125449417645389594541769198279319776769742116805846562359899504330395613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-122054632867737905016894194477280075639954677219953485834211443561788507470508158341451071453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH2) = N3.frac (-122054632867737905016894194477280075639954677219953485834211443561788507470508158341451071453) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-122054632867737905016894194477280075639954677219953485834211443561788507470508158341451071453 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH2)) = N3.frac (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH2)) = q11EdgeS002G034082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E2AtanDown ^ 2) 1 4 q11EdgeS002G034082E2AtanH2 q11EdgeS002G034082E2AtanH1 q11EdgeS002G034082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7e79933ffed037fa : q11EdgeS002G034082E2AtanH0 = N3.frac (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanH0_exact : hsum (-q11EdgeS002G034082E2AtanDown ^ 2) 0 6 = q11EdgeS002G034082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge8 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (-57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082E2AtanH0 = N3.frac (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e79933ffed037fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082E2AtanH1 = N3.frac (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f24fbe7d54ecc5a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-57425329370083143681 : Int) * (3211958089341827964886837430210621144624803734043774969345665408683199768952379927707945972842601 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-61482583734452470473423013550586246038254017048776733053062477980511821833690202595218212345850530037874209960251427 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH1) = N3.frac (-61482583734452470473423013550586246038254017048776733053062477980511821833690202595218212345850530037874209960251427) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-61482583734452470473423013550586246038254017048776733053062477980511821833690202595218212345850530037874209960251427 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH1)) = N3.frac (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082E2AtanDown ^ 2)) * q11EdgeS002G034082E2AtanH1)) = q11EdgeS002G034082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082E2AtanDown ^ 2) 0 5 q11EdgeS002G034082E2AtanH1 q11EdgeS002G034082E2AtanH0 q11EdgeS002G034082E2AtanH1_exact hBridge33
theorem q11EdgeS002G034082E2AtanP0_exact : (q11EdgeS002G034082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4e5d84822481624 : q11EdgeS002G034082E2AtanP1 = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanP1_exact : (q11EdgeS002G034082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G034082E2AtanP1 = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b4e5d84822481624
  have hBridge2 : q11EdgeS002G034082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge10 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (57425329370083143681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E2AtanP0 * (q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57425329370083143681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (57425329370083143681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E2AtanP0 * (q11EdgeS002G034082E2AtanDown ^ 2)) = q11EdgeS002G034082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2AtanDown ^ 2) 0 q11EdgeS002G034082E2AtanP0 q11EdgeS002G034082E2AtanP1 q11EdgeS002G034082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1327041d5a0a1201 : q11EdgeS002G034082E2AtanP2 = N3.frac (3297668453262533703432925334811690229761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanP2_exact : (q11EdgeS002G034082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G034082E2AtanP2 = N3.frac (3297668453262533703432925334811690229761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1327041d5a0a1201
  have hBridge2 : q11EdgeS002G034082E2AtanP1 = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b4e5d84822481624
  have hBridge3 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge10 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57425329370083143681 : Int) * (57425329370083143681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3297668453262533703432925334811690229761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E2AtanP1 * (q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (3297668453262533703432925334811690229761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3297668453262533703432925334811690229761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3297668453262533703432925334811690229761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E2AtanP1 * (q11EdgeS002G034082E2AtanDown ^ 2)) = q11EdgeS002G034082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2AtanDown ^ 2) 1 q11EdgeS002G034082E2AtanP1 q11EdgeS002G034082E2AtanP2 q11EdgeS002G034082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be3d12c07d023e91 : q11EdgeS002G034082E2AtanP3 = N3.frac (189369697081933629294283460565668814119370802748104065290241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanP3_exact : (q11EdgeS002G034082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G034082E2AtanP3 = N3.frac (189369697081933629294283460565668814119370802748104065290241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_be3d12c07d023e91
  have hBridge2 : q11EdgeS002G034082E2AtanP2 = N3.frac (3297668453262533703432925334811690229761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1327041d5a0a1201
  have hBridge3 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge10 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3297668453262533703432925334811690229761 : Int) * (57425329370083143681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (189369697081933629294283460565668814119370802748104065290241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E2AtanP2 * (q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (189369697081933629294283460565668814119370802748104065290241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189369697081933629294283460565668814119370802748104065290241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (189369697081933629294283460565668814119370802748104065290241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E2AtanP2 * (q11EdgeS002G034082E2AtanDown ^ 2)) = q11EdgeS002G034082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2AtanDown ^ 2) 2 q11EdgeS002G034082E2AtanP2 q11EdgeS002G034082E2AtanP3 q11EdgeS002G034082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d404a7df20b3061f : q11EdgeS002G034082E2AtanP4 = N3.frac (10874617227642911432388955301664154324311022892403966354272476359437464970117121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanP4_exact : (q11EdgeS002G034082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G034082E2AtanP4 = N3.frac (10874617227642911432388955301664154324311022892403966354272476359437464970117121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d404a7df20b3061f
  have hBridge2 : q11EdgeS002G034082E2AtanP3 = N3.frac (189369697081933629294283460565668814119370802748104065290241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_be3d12c07d023e91
  have hBridge3 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge10 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189369697081933629294283460565668814119370802748104065290241 : Int) * (57425329370083143681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10874617227642911432388955301664154324311022892403966354272476359437464970117121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E2AtanP3 * (q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (10874617227642911432388955301664154324311022892403966354272476359437464970117121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10874617227642911432388955301664154324311022892403966354272476359437464970117121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10874617227642911432388955301664154324311022892403966354272476359437464970117121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E2AtanP3 * (q11EdgeS002G034082E2AtanDown ^ 2)) = q11EdgeS002G034082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2AtanDown ^ 2) 3 q11EdgeS002G034082E2AtanP3 q11EdgeS002G034082E2AtanP4 q11EdgeS002G034082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_752b879d769e663c : q11EdgeS002G034082E2AtanP5 = N3.frac (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanP5_exact : (q11EdgeS002G034082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G034082E2AtanP5 = N3.frac (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_752b879d769e663c
  have hBridge2 : q11EdgeS002G034082E2AtanP4 = N3.frac (10874617227642911432388955301664154324311022892403966354272476359437464970117121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d404a7df20b3061f
  have hBridge3 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge10 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10874617227642911432388955301664154324311022892403966354272476359437464970117121 : Int) * (57425329370083143681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E2AtanP4 * (q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E2AtanP4 * (q11EdgeS002G034082E2AtanDown ^ 2)) = q11EdgeS002G034082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2AtanDown ^ 2) 4 q11EdgeS002G034082E2AtanP4 q11EdgeS002G034082E2AtanP5 q11EdgeS002G034082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0cf0682c11661299 : q11EdgeS002G034082E2AtanP6 = N3.frac (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanP6_exact : (q11EdgeS002G034082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G034082E2AtanP6 = N3.frac (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cf0682c11661299
  have hBridge2 : q11EdgeS002G034082E2AtanP5 = N3.frac (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_752b879d769e663c
  have hBridge3 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7577950209 : Int) * (7577950209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57425329370083143681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082E2AtanDown ^ 2) = (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanDown) := pow_two q11EdgeS002G034082E2AtanDown
  have hBridge10 : (q11EdgeS002G034082E2AtanDown ^ 2) = N3.frac (57425329370083143681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (624478476070974613456446490758317571563595111134183125220644794367929297588321990828067862441062401 : Int) * (57425329370083143681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082E2AtanP5 * (q11EdgeS002G034082E2AtanDown ^ 2)) = N3.frac (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082E2AtanP5 * (q11EdgeS002G034082E2AtanDown ^ 2)) = q11EdgeS002G034082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082E2AtanDown ^ 2) 5 q11EdgeS002G034082E2AtanP5 q11EdgeS002G034082E2AtanP6 q11EdgeS002G034082E2AtanP5_exact hBridge19
def q11EdgeS002G034082E2AtanSeries : QI := ⟨((28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359 : Rat) / (5005 * 2 ^ 507)), ((28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G034082E2AtanShifted : QI := ⟨((95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871 : Rat) / (477313995361328125 * 2 ^ 507)), ((19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G034082E2AtanPositive : QI := ⟨((43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067 : Rat) / (95462799072265625 * 2 ^ 507)), ((218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G034082E2AtanValue : QI := ⟨((1202167948259 : Rat) / 1099511627776), ((1202167948261 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8f71dcd88bd86802 : q11EdgeS002G034082E2AtanSeries.lo = N3.frac (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c1f4ec5e8ee3eb3 : q11EdgeS002G034082E2AtanSeries.hi = N3.frac (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanSeries_exact : atser q11EdgeS002G034082E2AtanRatio = q11EdgeS002G034082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082E2AtanRatio q11EdgeS002G034082E2AtanDown q11EdgeS002G034082E2AtanUp q11EdgeS002G034082E2AtanH0 q11EdgeS002G034082E2AtanP6 q11EdgeS002G034082E2AtanSeries
    q11EdgeS002G034082E2AtanDown_exact q11EdgeS002G034082E2AtanUp_exact q11EdgeS002G034082E2AtanH0_exact q11EdgeS002G034082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E2AtanDown = N3.frac (7577950209) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G034082E2AtanUp = N3.frac (15155900419) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082E2AtanH0 = N3.frac (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e79933ffed037fa
  have hBridge7 : q11EdgeS002G034082E2AtanP6 = N3.frac (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cf0682c11661299
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7577950209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7577950209 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7577950209 : Int) * (970803950095425515320082125053988057911126521607219829165192887002634072627857579262652302308018470859437439471199694813 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (7356703996523655353763749041450032939731125327838874520331317733586924254220794521995650080169379753625134354063202576788909565917 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanH0) = N3.frac (7356703996523655353763749041450032939731125327838874520331317733586924254220794521995650080169379753625134354063202576788909565917) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7577950209 : Int) * (35860882172903302113850685128197368708519174162468998454824781310313189224279374699065153554320554390349168943569838081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (271751979557076952390444941162016441997972935924989346796760128588867126137584435375170092481580537995342352378901363692010108929 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanP6) = N3.frac (271751979557076952390444941162016441997972935924989346796760128588867126137584435375170092481580537995342352378901363692010108929) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (271751979557076952390444941162016441997972935924989346796760128588867126137584435375170092481580537995342352378901363692010108929 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (271751979557076952390444941162016441997972935924989346796760128588867126137584435375170092481580537995342352378901363692010108929 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanP6) / (13 : Rat)) = N3.frac (271751979557076952390444941162016441997972935924989346796760128588867126137584435375170092481580537995342352378901363692010108929) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7356703996523655353763749041450032939731125327838874520331317733586924254220794521995650080169379753625134354063202576788909565917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (271751979557076952390444941162016441997972935924989346796760128588867126137584435375170092481580537995342352378901363692010108929 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanH0) - ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanP6) / (13 : Rat))) = N3.frac (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7356703996523655353763749041450032939731125327838874520331317733586924254220794521995650080169379753625134354063202576788909565917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (271751979557076952390444941162016441997972935924989346796760128588867126137584435375170092481580537995342352378901363692010108929 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28904555578143628848931596642188963086826195324360369096461798043320863313139849797804758785249896827850896195890061344818153608697852343461706532473698689 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanH0) + ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanP6) / (13 : Rat))) = N3.frac (28904555578143628848931596642188963086826195324360369096461798043320863313139849797804758785249896827850896195890061344818153608697852343461706532473698689) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15155900419 : Int) * 549755813888 - (7577950209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G034082E2AtanUp - q11EdgeS002G034082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((28904555578143628848931596642188963086826195324360369096461798043320863313139849797804758785249896827850896195890061344818153608697852343461706532473698689 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanH0) + ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G034082E2AtanUp - q11EdgeS002G034082E2AtanDown)) = N3.frac (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082E2AtanSeries.lo = N3.frac (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f71dcd88bd86802
  have hBridge52 : q11EdgeS002G034082E2AtanSeries.hi = N3.frac (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c1f4ec5e8ee3eb3
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanH0) - ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanP6) / (13 : Rat))) = q11EdgeS002G034082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanH0) + ((q11EdgeS002G034082E2AtanDown * q11EdgeS002G034082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G034082E2AtanUp - q11EdgeS002G034082E2AtanDown)) = q11EdgeS002G034082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11f3a1c848126876 : q11EdgeS002G034082E2AtanShifted.lo = N3.frac (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af2a214f78dae52f : q11EdgeS002G034082E2AtanShifted.hi = N3.frac (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanShifted_exact : atanS q11EdgeS002G034082E2AtanReduced = q11EdgeS002G034082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082E2AtanReduced q11EdgeS002G034082E2AtanRatio q11EdgeS002G034082E2AtanIndex q11EdgeS002G034082E2AtanSeries q11EdgeS002G034082E2AtanShifted
    q11EdgeS002G034082E2AtanIndex_exact q11EdgeS002G034082E2AtanRatio_exact q11EdgeS002G034082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G034082E2AtanSeries.lo = N3.frac (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f71dcd88bd86802
  have hBridge9 : q11EdgeS002G034082E2AtanSeries.hi = N3.frac (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c1f4ec5e8ee3eb3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (28904555578143628848931387393164704137572854681755674343801459604160201071342816292505745357562770887835657314918850527803897195086520589411663684689823359 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G034082E2AtanSeries.lo) = N3.frac (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (28904555580050898318454489845077744109179075861502914714630521262321117290547684948292176623226231306101967645554970254762323548589419374501115451902163329 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G034082E2AtanSeries.hi) = N3.frac (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G034082E2AtanShifted.lo = N3.frac (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11f3a1c848126876
  have hBridge21 : q11EdgeS002G034082E2AtanShifted.hi = N3.frac (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af2a214f78dae52f
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G034082E2AtanSeries.lo) = q11EdgeS002G034082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G034082E2AtanSeries.hi) = q11EdgeS002G034082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G034082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_350871cd7ceafd08 : q11EdgeS002G034082E2AtanPositive.lo = N3.frac (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd874c16936f5503 : q11EdgeS002G034082E2AtanPositive.hi = N3.frac (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082E2AtanPositive_exact : atanP q11EdgeS002G034082E2AtanMagnitude = q11EdgeS002G034082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082E2AtanMagnitude q11EdgeS002G034082E2AtanReduced q11EdgeS002G034082E2AtanShifted q11EdgeS002G034082E2AtanPositive
    q11EdgeS002G034082E2AtanReduced_exact q11EdgeS002G034082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E2AtanMagnitude = N3.frac (121790971867467755161) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (1 : Int) * 63008539912500000000 < (121790971867467755161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58782431954967755160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082E2AtanShifted.lo = N3.frac (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11f3a1c848126876
  have hBridge24 : q11EdgeS002G034082E2AtanShifted.hi = N3.frac (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af2a214f78dae52f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (19096445269766207295625568686111305799210977285435158084140806290710074641314492805657863208150190589822771771230562178026705742341285118866462252724474603784743246169277 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082E2AtanShifted.hi) = N3.frac (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (95482226348649145087172856151527100103994466292905802027711522449096910105572684857504982008597618224200573745432768950760934793972052609543340630073074161405931693729871 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082E2AtanShifted.lo) = N3.frac (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082E2AtanPositive.lo = N3.frac (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_350871cd7ceafd08
  have hBridge46 : q11EdgeS002G034082E2AtanPositive.hi = N3.frac (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd874c16936f5503
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082E2AtanShifted.hi) = q11EdgeS002G034082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082E2AtanShifted.lo) = q11EdgeS002G034082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082E2AtanValue_exact : atanI q11EdgeS002G034082E2AtanArgument = q11EdgeS002G034082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082E2AtanArgument q11EdgeS002G034082E2AtanMagnitude q11EdgeS002G034082E2AtanPositive q11EdgeS002G034082E2AtanValue
    q11EdgeS002G034082E2AtanMagnitude_exact q11EdgeS002G034082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E2AtanArgument = N3.frac (121790971867467755161) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (0 : Int) * 63008539912500000000 ≤ (121790971867467755161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121790971867467755161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082E2AtanPositive.lo = N3.frac (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_350871cd7ceafd08
  have hBridge10 : q11EdgeS002G034082E2AtanPositive.hi = N3.frac (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd874c16936f5503
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1202167948259 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31360877883636145054755006679305748229313960053034693209317105931650508275432717838898053706522317250548794373324130199390351845554371538753457899088034839329442986196992 rfl
  have hInt13 : (43732800006005540018754229024027036369108881693329833663601658788154446718778556382191002752407229525972250000682016745612153891609811060080759350950153608410040064736067 : Int) * 1099511627776 < ((1202167948259 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8637461941852600207491122306588133012981678229303049152411100360637454739717175098579404330809592677527836129748228578444443977229213403218976867964765160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS002G034082E2AtanPositive.lo) = N3.frac (1202167948259) 1099511627776 := root129_rdn_cert (1202167948259 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1202167948261 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156804390737561858520083310935557311289606965975177479169860739986049883010193335093098157469892481196077081062971276991794828829120179727191316506074401841973199995142143 rfl
  have hInt17 : (218664000030209591485726090894801829369160981825566503742058193902284140253935766239046546869568229678211471565063423415635279138360237254638637283869656523117295729973169 : Int) * 1099511627776 ≤ (1202167948261 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43187308389881867791147333993912094921871225436511232638780291475389932065556129594289132716767068444306071452390516897379150284797744982670857329189598158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS002G034082E2AtanPositive.hi) = N3.frac (1202167948261) 1099511627776 := root129_rup_cert (1202167948261 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082E2AtanValue.lo = N3.frac (1202167948259) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082E2AtanValue.hi = N3.frac (1202167948261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1202167948259 : Int) * 1099511627776 = (1202167948259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082E2AtanPositive.lo) = q11EdgeS002G034082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1202167948261 : Int) * 1099511627776 = (1202167948261 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082E2AtanPositive.hi) = q11EdgeS002G034082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082E2 : EV := ⟨⟨((-67279265011 : Rat) / 137438953472), ((-538234120081 : Rat) / 1099511627776)⟩, ⟨((-457087798097 : Rat) / 549755813888), ((-914175596179 : Rat) / 1099511627776)⟩, ⟨((1202167948259 : Rat) / 1099511627776), ((1202167948261 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082E2AtU_exact : edge q11EdgeS002G034082E2U q11EdgeS002G034082Y = q11EdgeS002G034082E2 := by
  refine q11Edge082_exact q11EdgeS002G034082E2U q11EdgeS002G034082Y q11EdgeS002G034082E2LogArgument q11EdgeS002G034082E2AtanArgument q11EdgeS002G034082E2LogValue q11EdgeS002G034082E2AtanValue q11EdgeS002G034082E2
    q11EdgeS002G034082E2LogArgument_exact q11EdgeS002G034082E2AtanArgument_exact q11EdgeS002G034082E2LogValue_exact q11EdgeS002G034082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082E2U = N3.frac (121790971867467755161) (314922578426440445000) := rfl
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
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (121790971867467755161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121790971867467755161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082E2LogValue.lo = N3.frac (-457087798097) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G034082E2LogValue.hi = N3.frac (-914175596179) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-457087798097 : Int) * (549755813888 : Int) = (-457087798097 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.lo) = N3.frac (-457087798097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-914175596179 : Int) * (1099511627776 : Int) = (-914175596179 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.hi) = N3.frac (-914175596179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082E2AtanValue.lo = N3.frac (1202167948259) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082E2AtanValue.hi = N3.frac (1202167948261) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-457087798097 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1006843611985 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1006843611985) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34626103682907055435947180032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (121790971867467755161 : Int) * (-1006843611985 : Int) * (34626103682907055435947180032000 : Int) = (-24524892404440951064364173040917 : Int) * 314922578426440445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.lo) - (1 : Rat))) = N3.frac (-24524892404440951064364173040917) (34626103682907055435947180032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1202167948259 : Int) * (2164131480181690964746698752 : Int) = (473417794683783977420859375 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.lo) = N3.frac (473417794683783977420859375) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34626103682907055435947180032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34626103682907055435947180032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-24524892404440951064364173040917 : Int) * 2164131480181690964746698752 + (473417794683783977420859375 : Int) * 34626103682907055435947180032000) * (34626103682907055435947180032000 : Int) = (-16950207689500407425630423040917 : Int) * 34626103682907055435947180032000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.lo)) = N3.frac (-16950207689500407425630423040917) (34626103682907055435947180032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-914175596179 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2013687223955 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2013687223955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (121790971867467755161 : Int) * (-2013687223955 : Int) * (69252207365814110871894360064000 : Int) = (-49049784808516529213125942816351 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.hi) - (1 : Rat))) = N3.frac (-49049784808516529213125942816351) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1202167948261 : Int) * (2164131480181690964746698752 : Int) = (473417794684571584169765625 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.hi) = N3.frac (473417794684571584169765625) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-49049784808516529213125942816351 : Int) * 2164131480181690964746698752 + (473417794684571584169765625 : Int) * 69252207365814110871894360064000) * (69252207365814110871894360064000 : Int) = (-33900415378610238519693442816351 : Int) * 69252207365814110871894360064000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.hi)) = N3.frac (-33900415378610238519693442816351) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34626103682907055435947180032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-538234120088 : Int) * 34626103682907055435947180032000 ≤ (-16950207689500407425630423040917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21470195683963588662297161105408 rfl
  have hInt80 : (-16950207689500407425630423040917 : Int) * 1099511627776 < ((-538234120088 : Int)+1) * 34626103682907055435947180032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13155907998943466773650018926591 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.lo))) = N3.frac (-538234120088) 1099511627776 := root129_rdn_cert (-538234120088 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69252207365814110871894360064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-538234120081 : Int)-1) * 69252207365814110871894360064000 < (-33900415378610238519693442816351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56870365265496769985859366682623 rfl
  have hInt84 : (-33900415378610238519693442816351 : Int) * 1099511627776 ≤ (-538234120081 : Int) * 69252207365814110871894360064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12381842100317340886034993381376 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.hi))) = N3.frac (-538234120081) 1099511627776 := root129_rup_cert (-538234120081 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082E2.g.lo = N3.frac (-67279265011) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-538234120088 : Int) * 137438953472 = (-67279265011 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.lo))) = q11EdgeS002G034082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082E2.g.hi = N3.frac (-538234120081) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-538234120081 : Int) * 1099511627776 = (-538234120081 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082E2AtanValue.hi))) = q11EdgeS002G034082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082E2.l.lo = N3.frac (-457087798097) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-457087798097 : Int) * 549755813888 = (-457087798097 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.lo) = q11EdgeS002G034082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082E2.l.hi = N3.frac (-914175596179) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-914175596179 : Int) * 1099511627776 = (-914175596179 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082E2LogValue.hi) = q11EdgeS002G034082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082E2.a.lo = N3.frac (1202167948259) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1202167948259 : Int) * 1099511627776 = (1202167948259 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082E2AtanValue.lo = q11EdgeS002G034082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082E2.a.hi = N3.frac (1202167948261) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1202167948261 : Int) * 1099511627776 = (1202167948261 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082E2AtanValue.hi = q11EdgeS002G034082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082E2_exact : edge (q11EdgeS002G034082X - 2) q11EdgeS002G034082Y = q11EdgeS002G034082E2 := by
  rw [q11EdgeS002G034082E2U_exact]
  exact q11EdgeS002G034082E2AtU_exact

end Li2Lean.P0.Q11Data
end
