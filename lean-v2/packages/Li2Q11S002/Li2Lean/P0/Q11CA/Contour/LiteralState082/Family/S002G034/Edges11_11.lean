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
def q11EdgeS002G034082F02U : Rat := ((1538942574786449757661 : Rat) / 314922578426440445000)
def q11EdgeS002G034082F02LogArgument : Rat := ((2372314324592252610879150590153045628190921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082F02AtanArgument : Rat := ((1538942574786449757661 : Rat) / 63008539912500000000)
theorem q11EdgeS002G034082F02U_exact : q11EdgeS002G034082X + frequencyEdge 2 = q11EdgeS002G034082F02U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 2 + (5 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (1538942574786449757661 : Int) * 314922578426440445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G034082X + frequencyEdge 2) = N3.frac (1538942574786449757661) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082F02U = N3.frac (1538942574786449757661) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1538942574786449757661 : Int) * 314922578426440445000 = (1538942574786449757661 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X + frequencyEdge 2) = q11EdgeS002G034082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082F02LogArgument_exact : q11EdgeS002G034082F02U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082F02LogArgument := by
  have hBridge1 : q11EdgeS002G034082F02U = N3.frac (1538942574786449757661) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1538942574786449757661 : Int) * (1538942574786449757661 : Int) * (99176230402757532787585873131798025000000 : Int) = (2368344248490347505371494340153045628190921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082F02U * q11EdgeS002G034082F02U) = N3.frac (2368344248490347505371494340153045628190921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02U ^ 2) = (q11EdgeS002G034082F02U * q11EdgeS002G034082F02U) := pow_two q11EdgeS002G034082F02U
  have hBridge8 : (q11EdgeS002G034082F02U ^ 2) = N3.frac (2368344248490347505371494340153045628190921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2368344248490347505371494340153045628190921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (2372314324592252610879150590153045628190921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082F02U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (2372314324592252610879150590153045628190921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082F02LogArgument = N3.frac (2372314324592252610879150590153045628190921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2372314324592252610879150590153045628190921 : Int) * 99176230402757532787585873131798025000000 = (2372314324592252610879150590153045628190921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082F02U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082F02AtanArgument_exact : q11EdgeS002G034082F02U / q11EdgeS002G034082Y = q11EdgeS002G034082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G034082F02U = N3.frac (1538942574786449757661) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1538942574786449757661 : Int) * 62984515685288089 * (63008539912500000000 : Int) = (1538942574786449757661 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082F02U / q11EdgeS002G034082Y) = N3.frac (1538942574786449757661) (63008539912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082F02AtanArgument = N3.frac (1538942574786449757661) (63008539912500000000) := rfl
  have hInt10 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1538942574786449757661 : Int) * 63008539912500000000 = (1538942574786449757661 : Int) * 63008539912500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082F02U / q11EdgeS002G034082Y) = q11EdgeS002G034082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082F02LogK : Int := 5
def q11EdgeS002G034082F02LogDown : Rat := ((821891487391 : Rat) / 1099511627776)
def q11EdgeS002G034082F02LogUp : Rat := ((25684108981 : Rat) / 34359738368)
def q11EdgeS002G034082F02LogY : Rat := ((-277620140385 : Rat) / 1921403115167)
theorem q11EdgeS002G034082F02LogK_exact : logRed q11EdgeS002G034082F02LogArgument = q11EdgeS002G034082F02LogK := by
  have hBridge1 : q11EdgeS002G034082F02LogArgument = N3.frac (2372314324592252610879150590153045628190921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12802046842232501470164950737017645672519 : Int) * 2372314324592252610879150590153045628190921 + (306227399293094577518091433827744325301455 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082F02LogArgument.num = (2372314324592252610879150590153045628190921 : Int) ∧ q11EdgeS002G034082F02LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (-12802046842232501470164950737017645672519) (306227399293094577518091433827744325301455) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2372314324592252610879150590153045628190921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2372314324592252610879150590153045628190921 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2372314324592252610879150590153045628190921 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1586819686444120524601373970108768400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2372314324592252610879150590153045628190921 : Int) * 1 * (1586819686444120524601373970108768400000000 : Int) = (2372314324592252610879150590153045628190921 : Int) * 99176230402757532787585873131798025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082F02LogArgument / pow2z (4 : Int)) = N3.frac (2372314324592252610879150590153045628190921) (1586819686444120524601373970108768400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1586819686444120524601373970108768400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586819686444120524601373970108768399999999 rfl
  have hInt41 : (4 : Int) * 1586819686444120524601373970108768400000000 < (2372314324592252610879150590153045628190921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769664228000275734231955890024063284572762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G034082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G034082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2372314324592252610879150590153045628190921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G034082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G034082F02LogDown_exact : rdn (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK) = q11EdgeS002G034082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogArgument = N3.frac (2372314324592252610879150590153045628190921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3173639372888241049202747940217536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2372314324592252610879150590153045628190921 : Int) * 1 * (3173639372888241049202747940217536800000000 : Int) = (2372314324592252610879150590153045628190921 : Int) * 99176230402757532787585873131798025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK) = N3.frac (2372314324592252610879150590153045628190921) (3173639372888241049202747940217536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3173639372888241049202747940217536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821891487391 : Int) * 3173639372888241049202747940217536800000000 ≤ (2372314324592252610879150590153045628190921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2992780123331872489553366961921534014621696 rfl
  have hInt18 : (2372314324592252610879150590153045628190921 : Int) * 1099511627776 < ((821891487391 : Int)+1) * 3173639372888241049202747940217536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180859249556368559649380978296002785378303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK)) = N3.frac (821891487391) 1099511627776 := root129_rdn_cert (821891487391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F02LogDown = N3.frac (821891487391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821891487391 : Int) * 1099511627776 = (821891487391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK)) = q11EdgeS002G034082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F02LogUp_exact : rup (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK) = q11EdgeS002G034082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogArgument = N3.frac (2372314324592252610879150590153045628190921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3173639372888241049202747940217536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2372314324592252610879150590153045628190921 : Int) * 1 * (3173639372888241049202747940217536800000000 : Int) = (2372314324592252610879150590153045628190921 : Int) * 99176230402757532787585873131798025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK) = N3.frac (2372314324592252610879150590153045628190921) (3173639372888241049202747940217536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3173639372888241049202747940217536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821891487392 : Int)-1) * 3173639372888241049202747940217536800000000 < (2372314324592252610879150590153045628190921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2992780123331872489553366961921534014621695 rfl
  have hInt18 : (2372314324592252610879150590153045628190921 : Int) * 1099511627776 ≤ (821891487392 : Int) * 3173639372888241049202747940217536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180859249556368559649380978296002785378304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK)) = N3.frac (821891487392) 1099511627776 := root129_rup_cert (821891487392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082F02LogUp = N3.frac (25684108981) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821891487392 : Int) * 34359738368 = (25684108981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082F02LogArgument / pow2z q11EdgeS002G034082F02LogK)) = q11EdgeS002G034082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082F02LogY_exact : logCoordinate q11EdgeS002G034082F02LogDown = q11EdgeS002G034082F02LogY := by
  have hBridge1 : q11EdgeS002G034082F02LogDown = N3.frac (821891487391) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((821891487391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277620140385 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082F02LogDown - (1 : Rat)) = N3.frac (-277620140385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((821891487391 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1921403115167 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082F02LogDown + (1 : Rat)) = N3.frac (1921403115167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277620140385 : Int) * 1099511627776 * (1921403115167 : Int) = (-277620140385 : Int) * 1099511627776 * (1921403115167 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082F02LogDown - (1 : Rat)) / (q11EdgeS002G034082F02LogDown + (1 : Rat))) = N3.frac (-277620140385) (1921403115167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082F02LogDown = ((q11EdgeS002G034082F02LogDown - (1 : Rat)) / (q11EdgeS002G034082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082F02LogDown = N3.frac (-277620140385) (1921403115167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt23 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277620140385 : Int) * 1921403115167 = (-277620140385 : Int) * 1921403115167 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082F02LogDown = q11EdgeS002G034082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082F02LogH0 : Rat := ((7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764 : Rat) / 7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939)
def q11EdgeS002G034082F02LogH1 : Rat := ((2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491 : Rat) / 6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353)
def q11EdgeS002G034082F02LogH2 : Rat := ((561872013231435485033170331695052992928287587210802164984643403968864897184 : Rat) / 2767410806037296022064810484713376813657983229532936279669500656857228450295)
def q11EdgeS002G034082F02LogH3 : Rat := ((152398396581585722053633369776344671205041107746231 : Rat) / 1049457092871646265674116159344283538351564191776717)
def q11EdgeS002G034082F02LogH4 : Rat := ((41303345721834454491350804 : Rat) / 365487203166371734678351011)
def q11EdgeS002G034082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F02LogP1 : Rat := ((77072942347387107948225 : Rat) / 3691789930973451865437889)
def q11EdgeS002G034082F02LogP2 : Rat := ((5940238442083656965560371624531728969280650625 : Rat) / 13629312894436964489274235835640045952617716776321)
def q11EdgeS002G034082F02LogP3 : Rat := ((457831654976446305372841761707171482668538307360984543592636813890625 : Rat) / 50316560109769018582996554267515942066508785991507932357627284670131426369)
def q11EdgeS002G034082F02LogP4 : Rat := ((35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625 : Rat) / 185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041)
def q11EdgeS002G034082F02LogP5 : Rat := ((2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625 : Rat) / 685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449)
def q11EdgeS002G034082F02LogP6 : Rat := ((209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625 : Rat) / 2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161)
theorem q11EdgeS002G034082F02LogH6_exact : hsum (q11EdgeS002G034082F02LogY ^ 2) 6 0 = q11EdgeS002G034082F02LogH6 := by
  have hBridge1 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt2 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge6 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge8 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082F02LogH5_exact : hsum (q11EdgeS002G034082F02LogY ^ 2) 5 1 = q11EdgeS002G034082F02LogH5 := by
  have hBridge1 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt2 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge6 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge8 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77072942347387107948225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3691789930973451865437889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH6)) = q11EdgeS002G034082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 5 0 q11EdgeS002G034082F02LogH6 q11EdgeS002G034082F02LogH5 q11EdgeS002G034082F02LogH6_exact hBridge32
theorem q11EdgeS002G034082F02LogH4_exact : hsum (q11EdgeS002G034082F02LogY ^ 2) 4 2 = q11EdgeS002G034082F02LogH4 := by
  have hBridge1 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt2 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge6 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge8 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogH4 = N3.frac (41303345721834454491350804) (365487203166371734678351011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40609689240707970519816779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77072942347387107948225 : Int) * (1 : Int) * (40609689240707970519816779 : Int) = (77072942347387107948225 : Int) * 3691789930973451865437889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH5) = N3.frac (77072942347387107948225) (40609689240707970519816779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40609689240707970519816779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365487203166371734678351011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40609689240707970519816779 + (77072942347387107948225 : Int) * 9) * (365487203166371734678351011 : Int) = (41303345721834454491350804 : Int) * 9 * 40609689240707970519816779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH5)) = N3.frac (41303345721834454491350804) (365487203166371734678351011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365487203166371734678351011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365487203166371734678351011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41303345721834454491350804 : Int) * 365487203166371734678351011 = (41303345721834454491350804 : Int) * 365487203166371734678351011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH5)) = q11EdgeS002G034082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 4 1 q11EdgeS002G034082F02LogH5 q11EdgeS002G034082F02LogH4 q11EdgeS002G034082F02LogH5_exact hBridge32
theorem q11EdgeS002G034082F02LogH3_exact : hsum (q11EdgeS002G034082F02LogY ^ 2) 3 3 = q11EdgeS002G034082F02LogH3 := by
  have hBridge1 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt2 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge6 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge8 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogH3 = N3.frac (152398396581585722053633369776344671205041107746231) (1049457092871646265674116159344283538351564191776717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F02LogH4 = N3.frac (41303345721834454491350804) (365487203166371734678351011) := rfl
  have hInt19 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365487203166371734678351011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149922441838806609382016594192040505478794884539531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77072942347387107948225 : Int) * (41303345721834454491350804 : Int) * (149922441838806609382016594192040505478794884539531 : Int) = (353707820397016095945253654900595103749460458100 : Int) * 3691789930973451865437889 * 365487203166371734678351011 := rfl
  have hBridge23 : ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH4) = N3.frac (353707820397016095945253654900595103749460458100) (149922441838806609382016594192040505478794884539531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149922441838806609382016594192040505478794884539531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1049457092871646265674116159344283538351564191776717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149922441838806609382016594192040505478794884539531 + (353707820397016095945253654900595103749460458100 : Int) * 7) * (1049457092871646265674116159344283538351564191776717 : Int) = (152398396581585722053633369776344671205041107746231 : Int) * 7 * 149922441838806609382016594192040505478794884539531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH4)) = N3.frac (152398396581585722053633369776344671205041107746231) (1049457092871646265674116159344283538351564191776717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1049457092871646265674116159344283538351564191776717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1049457092871646265674116159344283538351564191776717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152398396581585722053633369776344671205041107746231 : Int) * 1049457092871646265674116159344283538351564191776717 = (152398396581585722053633369776344671205041107746231 : Int) * 1049457092871646265674116159344283538351564191776717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH4)) = q11EdgeS002G034082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 3 2 q11EdgeS002G034082F02LogH4 q11EdgeS002G034082F02LogH3 q11EdgeS002G034082F02LogH4_exact hBridge32
theorem q11EdgeS002G034082F02LogH2_exact : hsum (q11EdgeS002G034082F02LogY ^ 2) 2 4 = q11EdgeS002G034082F02LogH2 := by
  have hBridge1 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt2 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge6 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge8 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogH2 = N3.frac (561872013231435485033170331695052992928287587210802164984643403968864897184) (2767410806037296022064810484713376813657983229532936279669500656857228450295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F02LogH3 = N3.frac (152398396581585722053633369776344671205041107746231) (1049457092871646265674116159344283538351564191776717) := rfl
  have hInt19 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1049457092871646265674116159344283538351564191776717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (553482161207459204412962096942675362731596645906587255933900131371445690059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77072942347387107948225 : Int) * (152398396581585722053633369776344671205041107746231 : Int) * (553482161207459204412962096942675362731596645906587255933900131371445690059 : Int) = (1677970404795256124041646950475526039338188260842981810148654519483841425 : Int) * 3691789930973451865437889 * 1049457092871646265674116159344283538351564191776717 := rfl
  have hBridge23 : ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH3) = N3.frac (1677970404795256124041646950475526039338188260842981810148654519483841425) (553482161207459204412962096942675362731596645906587255933900131371445690059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (553482161207459204412962096942675362731596645906587255933900131371445690059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2767410806037296022064810484713376813657983229532936279669500656857228450295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 553482161207459204412962096942675362731596645906587255933900131371445690059 + (1677970404795256124041646950475526039338188260842981810148654519483841425 : Int) * 5) * (2767410806037296022064810484713376813657983229532936279669500656857228450295 : Int) = (561872013231435485033170331695052992928287587210802164984643403968864897184 : Int) * 5 * 553482161207459204412962096942675362731596645906587255933900131371445690059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH3)) = N3.frac (561872013231435485033170331695052992928287587210802164984643403968864897184) (2767410806037296022064810484713376813657983229532936279669500656857228450295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2767410806037296022064810484713376813657983229532936279669500656857228450295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2767410806037296022064810484713376813657983229532936279669500656857228450295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (561872013231435485033170331695052992928287587210802164984643403968864897184 : Int) * 2767410806037296022064810484713376813657983229532936279669500656857228450295 = (561872013231435485033170331695052992928287587210802164984643403968864897184 : Int) * 2767410806037296022064810484713376813657983229532936279669500656857228450295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH3)) = q11EdgeS002G034082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 2 3 q11EdgeS002G034082F02LogH3 q11EdgeS002G034082F02LogH2 q11EdgeS002G034082F02LogH3_exact hBridge32
theorem q11EdgeS002G034082F02LogH1_exact : hsum (q11EdgeS002G034082F02LogY ^ 2) 1 5 = q11EdgeS002G034082F02LogH1 := by
  have hBridge1 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt2 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge6 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge8 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogH1 = N3.frac (2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491) (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F02LogH2 = N3.frac (561872013231435485033170331695052992928287587210802164984643403968864897184) (2767410806037296022064810484713376813657983229532936279669500656857228450295) := rfl
  have hInt19 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2767410806037296022064810484713376813657983229532936279669500656857228450295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2043339869719122774051580595500839978395951479788469973419793354376257274622635715230256491809245451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77072942347387107948225 : Int) * (561872013231435485033170331695052992928287587210802164984643403968864897184 : Int) * (2043339869719122774051580595500839978395951479788469973419793354376257274622635715230256491809245451 : Int) = (8661025856479350685643717880009266874448224513001800927986422518217949690087636352595824764059680 : Int) * 3691789930973451865437889 * 2767410806037296022064810484713376813657983229532936279669500656857228450295 := rfl
  have hBridge23 : ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH2) = N3.frac (8661025856479350685643717880009266874448224513001800927986422518217949690087636352595824764059680) (2043339869719122774051580595500839978395951479788469973419793354376257274622635715230256491809245451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2043339869719122774051580595500839978395951479788469973419793354376257274622635715230256491809245451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2043339869719122774051580595500839978395951479788469973419793354376257274622635715230256491809245451 + (8661025856479350685643717880009266874448224513001800927986422518217949690087636352595824764059680 : Int) * 3) * (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 : Int) = (2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491 : Int) * 3 * 2043339869719122774051580595500839978395951479788469973419793354376257274622635715230256491809245451 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH2)) = N3.frac (2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491) (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491 : Int) * 6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 = (2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491 : Int) * 6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH2)) = q11EdgeS002G034082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 1 4 q11EdgeS002G034082F02LogH2 q11EdgeS002G034082F02LogH1 q11EdgeS002G034082F02LogH2_exact hBridge32
theorem q11EdgeS002G034082F02LogH0_exact : hsum (q11EdgeS002G034082F02LogY ^ 2) 0 6 = q11EdgeS002G034082F02LogH0 := by
  have hBridge1 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt2 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge6 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge8 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082F02LogH0 = N3.frac (7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764) (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082F02LogH1 = N3.frac (2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491) (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353) := rfl
  have hInt19 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77072942347387107948225 : Int) * (2069322947288560826108511749140867779019296153327475376203752621930911123692898624288043966101424491 : Int) * (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) = (53162936071498806627867934338638068702774125286119851439270731851510881840194966848621871230729127333510978087986924992825 : Int) * 3691789930973451865437889 * 6130019609157368322154741786502519935187854439365409920259380063128771823867907145690769475427736353 := rfl
  have hBridge23 : ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH1) = N3.frac (53162936071498806627867934338638068702774125286119851439270731851510881840194966848621871230729127333510978087986924992825) (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 + (53162936071498806627867934338638068702774125286119851439270731851510881840194966848621871230729127333510978087986924992825 : Int) * 1) * (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) = (7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764 : Int) * 1 * 7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH1)) = N3.frac (7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764) (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764 : Int) * 7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 = (7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764 : Int) * 7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082F02LogY ^ 2) * q11EdgeS002G034082F02LogH1)) = q11EdgeS002G034082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 0 5 q11EdgeS002G034082F02LogH1 q11EdgeS002G034082F02LogH0 q11EdgeS002G034082F02LogH1_exact hBridge32
theorem q11EdgeS002G034082F02LogP0_exact : (q11EdgeS002G034082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F02LogP0 := by
  have hBridge1 : q11EdgeS002G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082F02LogP1_exact : (q11EdgeS002G034082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F02LogP1 := by
  have hBridge1 : q11EdgeS002G034082F02LogP1 = N3.frac (77072942347387107948225) (3691789930973451865437889) := rfl
  have hBridge2 : q11EdgeS002G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt4 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge8 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge10 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77072942347387107948225 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1 * 3691789930973451865437889 := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogP0 * (q11EdgeS002G034082F02LogY ^ 2)) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77072942347387107948225 : Int) * 3691789930973451865437889 = (77072942347387107948225 : Int) * 3691789930973451865437889 := rfl
  have hBridge19 : (q11EdgeS002G034082F02LogP0 * (q11EdgeS002G034082F02LogY ^ 2)) = q11EdgeS002G034082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 0 q11EdgeS002G034082F02LogP0 q11EdgeS002G034082F02LogP1 q11EdgeS002G034082F02LogP0_exact hBridge19
theorem q11EdgeS002G034082F02LogP2_exact : (q11EdgeS002G034082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F02LogP2 := by
  have hBridge1 : q11EdgeS002G034082F02LogP2 = N3.frac (5940238442083656965560371624531728969280650625) (13629312894436964489274235835640045952617716776321) := rfl
  have hBridge2 : q11EdgeS002G034082F02LogP1 = N3.frac (77072942347387107948225) (3691789930973451865437889) := rfl
  have hBridge3 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt4 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge8 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge10 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge9.trans hBridge8
  have hInt11 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13629312894436964489274235835640045952617716776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77072942347387107948225 : Int) * (77072942347387107948225 : Int) * (13629312894436964489274235835640045952617716776321 : Int) = (5940238442083656965560371624531728969280650625 : Int) * 3691789930973451865437889 * 3691789930973451865437889 := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogP1 * (q11EdgeS002G034082F02LogY ^ 2)) = N3.frac (5940238442083656965560371624531728969280650625) (13629312894436964489274235835640045952617716776321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13629312894436964489274235835640045952617716776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13629312894436964489274235835640045952617716776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5940238442083656965560371624531728969280650625 : Int) * 13629312894436964489274235835640045952617716776321 = (5940238442083656965560371624531728969280650625 : Int) * 13629312894436964489274235835640045952617716776321 := rfl
  have hBridge19 : (q11EdgeS002G034082F02LogP1 * (q11EdgeS002G034082F02LogY ^ 2)) = q11EdgeS002G034082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 1 q11EdgeS002G034082F02LogP1 q11EdgeS002G034082F02LogP2 q11EdgeS002G034082F02LogP1_exact hBridge19
theorem q11EdgeS002G034082F02LogP3_exact : (q11EdgeS002G034082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F02LogP3 := by
  have hBridge1 : q11EdgeS002G034082F02LogP3 = N3.frac (457831654976446305372841761707171482668538307360984543592636813890625) (50316560109769018582996554267515942066508785991507932357627284670131426369) := rfl
  have hBridge2 : q11EdgeS002G034082F02LogP2 = N3.frac (5940238442083656965560371624531728969280650625) (13629312894436964489274235835640045952617716776321) := rfl
  have hBridge3 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt4 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge8 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge10 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge9.trans hBridge8
  have hInt11 : (13629312894436964489274235835640045952617716776321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50316560109769018582996554267515942066508785991507932357627284670131426369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5940238442083656965560371624531728969280650625 : Int) * (77072942347387107948225 : Int) * (50316560109769018582996554267515942066508785991507932357627284670131426369 : Int) = (457831654976446305372841761707171482668538307360984543592636813890625 : Int) * 13629312894436964489274235835640045952617716776321 * 3691789930973451865437889 := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogP2 * (q11EdgeS002G034082F02LogY ^ 2)) = N3.frac (457831654976446305372841761707171482668538307360984543592636813890625) (50316560109769018582996554267515942066508785991507932357627284670131426369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50316560109769018582996554267515942066508785991507932357627284670131426369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50316560109769018582996554267515942066508785991507932357627284670131426369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (457831654976446305372841761707171482668538307360984543592636813890625 : Int) * 50316560109769018582996554267515942066508785991507932357627284670131426369 = (457831654976446305372841761707171482668538307360984543592636813890625 : Int) * 50316560109769018582996554267515942066508785991507932357627284670131426369 := rfl
  have hBridge19 : (q11EdgeS002G034082F02LogP2 * (q11EdgeS002G034082F02LogY ^ 2)) = q11EdgeS002G034082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 2 q11EdgeS002G034082F02LogP2 q11EdgeS002G034082F02LogP3 q11EdgeS002G034082F02LogP2_exact hBridge19
theorem q11EdgeS002G034082F02LogP4_exact : (q11EdgeS002G034082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F02LogP4 := by
  have hBridge1 : q11EdgeS002G034082F02LogP4 = N3.frac (35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625) (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041) := rfl
  have hBridge2 : q11EdgeS002G034082F02LogP3 = N3.frac (457831654976446305372841761707171482668538307360984543592636813890625) (50316560109769018582996554267515942066508785991507932357627284670131426369) := rfl
  have hBridge3 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt4 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge8 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge10 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge9.trans hBridge8
  have hInt11 : (50316560109769018582996554267515942066508785991507932357627284670131426369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (457831654976446305372841761707171482668538307360984543592636813890625 : Int) * (77072942347387107948225 : Int) * (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 : Int) = (35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625 : Int) * 50316560109769018582996554267515942066508785991507932357627284670131426369 * 3691789930973451865437889 := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogP3 * (q11EdgeS002G034082F02LogY ^ 2)) = N3.frac (35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625) (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625 : Int) * 185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 = (35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625 : Int) * 185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 := rfl
  have hBridge19 : (q11EdgeS002G034082F02LogP3 * (q11EdgeS002G034082F02LogY ^ 2)) = q11EdgeS002G034082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 3 q11EdgeS002G034082F02LogP3 q11EdgeS002G034082F02LogP4 q11EdgeS002G034082F02LogP3_exact hBridge19
theorem q11EdgeS002G034082F02LogP5_exact : (q11EdgeS002G034082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F02LogP5 := by
  have hBridge1 : q11EdgeS002G034082F02LogP5 = N3.frac (2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625) (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449) := rfl
  have hBridge2 : q11EdgeS002G034082F02LogP4 = N3.frac (35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625) (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041) := rfl
  have hBridge3 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt4 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge8 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge10 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge9.trans hBridge8
  have hInt11 : (185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35286432748808472009532577679585502548166820199918176457395730551787993096039676023312890625 : Int) * (77072942347387107948225 : Int) * (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 : Int) = (2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625 : Int) * 185758169974465706731961872318258179854177407253497270310890304943296115874785065020932408346295041 * 3691789930973451865437889 := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogP4 * (q11EdgeS002G034082F02LogY ^ 2)) = N3.frac (2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625) (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625 : Int) * 685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 = (2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625 : Int) * 685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 := rfl
  have hBridge19 : (q11EdgeS002G034082F02LogP4 * (q11EdgeS002G034082F02LogY ^ 2)) = q11EdgeS002G034082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 4 q11EdgeS002G034082F02LogP4 q11EdgeS002G034082F02LogP5 q11EdgeS002G034082F02LogP4_exact hBridge19
theorem q11EdgeS002G034082F02LogP6_exact : (q11EdgeS002G034082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F02LogP6 := by
  have hBridge1 : q11EdgeS002G034082F02LogP6 = N3.frac (209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625) (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161) := rfl
  have hBridge2 : q11EdgeS002G034082F02LogP5 = N3.frac (2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625) (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449) := rfl
  have hBridge3 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hInt4 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge8 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge10 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge9.trans hBridge8
  have hInt11 : (685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2719629196893867754717438288330099975538722699166484995220846652183208450038677581281951031441120177232037587890625 : Int) * (77072942347387107948225 : Int) * (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 : Int) = (209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625 : Int) * 685780141507787490325362153257211457098033371570094361066180133365661784951280411945554125246566659453330674860052254208449 * 3691789930973451865437889 := rfl
  have hBridge15 : (q11EdgeS002G034082F02LogP5 * (q11EdgeS002G034082F02LogY ^ 2)) = N3.frac (209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625) (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625 : Int) * 2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 = (209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625 : Int) * 2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 := rfl
  have hBridge19 : (q11EdgeS002G034082F02LogP5 * (q11EdgeS002G034082F02LogY ^ 2)) = q11EdgeS002G034082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02LogY ^ 2) 5 q11EdgeS002G034082F02LogP5 q11EdgeS002G034082F02LogP6 q11EdgeS002G034082F02LogP5_exact hBridge19
def q11EdgeS002G034082F02LogPositive : QI := ⟨((1745322368017 : Rat) / 549755813888), ((1745322368045 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082F02LogPositive_exact : logPos q11EdgeS002G034082F02LogArgument q11EdgeS002G034082F02LogK = q11EdgeS002G034082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082F02LogArgument q11EdgeS002G034082F02LogK q11EdgeS002G034082F02LogDown q11EdgeS002G034082F02LogUp q11EdgeS002G034082F02LogY q11EdgeS002G034082F02LogH0 q11EdgeS002G034082F02LogP6 q11EdgeS002G034082F02LogPositive
    q11EdgeS002G034082F02LogDown_exact q11EdgeS002G034082F02LogUp_exact q11EdgeS002G034082F02LogY_exact q11EdgeS002G034082F02LogH0_exact q11EdgeS002G034082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F02LogDown = N3.frac (821891487391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082F02LogUp = N3.frac (25684108981) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G034082F02LogY = N3.frac (-277620140385) (1921403115167) := rfl
  have hBridge7 : q11EdgeS002G034082F02LogH0 = N3.frac (7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764) (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939) := rfl
  have hBridge8 : q11EdgeS002G034082F02LogP6 = N3.frac (209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625) (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (821891487391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821891487390 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1921403115167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921403115166 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277620140385 : Int) * 1 < (0 : Int) * 1921403115167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277620140384 rfl
  have hBridge16 : q11EdgeS002G034082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082F02LogY) = N3.frac (277620140385) (1921403115167) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277620140385) (1921403115167))
  have hInt18 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277620140385 : Int) * (7596744492657161200206851620167964096781141212557157823167252198873790516304279498249717248942962381320148401548561721285764 : Int) * (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 : Int) = (-2109009272520456694077001237829894889828020150050627279704293560786041662033475705680363864438101209159873500866945056458191044381979140 : Int) * 1921403115167 * 7543581556585662393578983685829326028078367087271037971727981467022279634464084531401095377712233253986637423460574796292939 := rfl
  have hBridge22 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0) = N3.frac (-2109009272520456694077001237829894889828020150050627279704293560786041662033475705680363864438101209159873500866945056458191044381979140) (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2109009272520456694077001237829894889828020150050627279704293560786041662033475705680363864438101209159873500866945056458191044381979140 : Int) * (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 : Int) = (-4218018545040913388154002475659789779656040300101254559408587121572083324066951411360727728876202418319747001733890112916382088763958280 : Int) * 1 * 14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) = N3.frac (-4218018545040913388154002475659789779656040300101254559408587121572083324066951411360727728876202418319747001733890112916382088763958280) (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4864524290410822330790857941212609263900261744781781630184636037764722936511665512261504029645828416383860404330825518136838820069262737405749576323926405049887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277620140385 : Int) * (209609824298471771015521848161609313419865605821918640624408456480429577429588229182157173098321001473909349549535028397181292949462890625 : Int) * (4864524290410822330790857941212609263900261744781781630184636037764722936511665512261504029645828416383860404330825518136838820069262737405749576323926405049887 : Int) = (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625 : Int) * 1921403115167 * 2531756221279998831394159645863686758434877449505517792458254948974720674392623309366257552352132730429686140250203525206138135859032199350468524161 := rfl
  have hBridge32 : ((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) = N3.frac (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625) (4864524290410822330790857941212609263900261744781781630184636037764722936511665512261504029645828416383860404330825518136838820069262737405749576323926405049887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1921403115167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277620140385 : Int) * (-277620140385 : Int) * (3691789930973451865437889 : Int) = (77072942347387107948225 : Int) * 1921403115167 * 1921403115167 := rfl
  have hBridge37 : (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) = N3.frac (77072942347387107948225) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082F02LogY ^ 2) = (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogY) := pow_two q11EdgeS002G034082F02LogY
  have hBridge39 : (q11EdgeS002G034082F02LogY ^ 2) = N3.frac (77072942347387107948225) (3691789930973451865437889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3691789930973451865437889 - (77072942347387107948225 : Int) * 1) * (3691789930973451865437889 : Int) = (3614716988626064757489664 : Int) * 1 * 3691789930973451865437889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2)) = N3.frac (3614716988626064757489664) (3691789930973451865437889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4864524290410822330790857941212609263900261744781781630184636037764722936511665512261504029645828416383860404330825518136838820069262737405749576323926405049887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3691789930973451865437889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4762968349473674352191899904745081591904997029711497279322876499852192292509477270673186893081956248541106498407732178617372477364488069133180330457420856819712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3614716988626064757489664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625 : Int) * 3691789930973451865437889 * (4762968349473674352191899904745081591904997029711497279322876499852192292509477270673186893081956248541106498407732178617372477364488069133180330457420856819712 : Int) = (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625 : Int) * 4864524290410822330790857941212609263900261744781781630184636037764722936511665512261504029645828416383860404330825518136838820069262737405749576323926405049887 * (3614716988626064757489664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))) = N3.frac (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625) (4762968349473674352191899904745081591904997029711497279322876499852192292509477270673186893081956248541106498407732178617372477364488069133180330457420856819712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4762968349473674352191899904745081591904997029711497279322876499852192292509477270673186893081956248541106498407732178617372477364488069133180330457420856819712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625 : Int) * (2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 : Int) = (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625 : Int) * 1 * 4762968349473674352191899904745081591904997029711497279322876499852192292509477270673186893081956248541106498407732178617372477364488069133180330457420856819712 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2)))) = N3.frac (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625) (2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G034082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G034082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G034082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25684108981 : Int) * 1099511627776 - (821891487391 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G034082F02LogUp - q11EdgeS002G034082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821891487391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (821891487391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (821891487391 : Int) = (1 : Int) * 1099511627776 * (821891487391 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082F02LogUp - q11EdgeS002G034082F02LogDown) / q11EdgeS002G034082F02LogDown) = N3.frac (1) (821891487391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4218018545040913388154002475659789779656040300101254559408587121572083324066951411360727728876202418319747001733890112916382088763958280 : Int) * 2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 - (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625 : Int) * 14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813) * (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) = (-7623471647189703765668413857919723582922192869801382439665890104554508402509918607491893384767108195080423258091865352098871285955467152361936647481690817905835 : Int) * 14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 * 2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) = N3.frac (-7623471647189703765668413857919723582922192869801382439665890104554508402509918607491893384767108195080423258091865352098871285955467152361936647481690817905835) (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7623471647189703765668413857919723582922192869801382439665890104554508402509918607491893384767108195080423258091865352098871285955467152361936647481690817905835 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416) * (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 : Int) = (7931335031747195391148986146303545570773584958322299106419130043169977313182796533775720798307743137402210804544272225151623957789803224309683642988220653034384654118178318661 : Int) * 26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) + ((q11EdgeS002G034082F02LogK : Rat) * L2.lo)) = N3.frac (7931335031747195391148986146303545570773584958322299106419130043169977313182796533775720798307743137402210804544272225151623957789803224309683642988220653034384654118178318661) (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4218018545040913388154002475659789779656040300101254559408587121572083324066951411360727728876202418319747001733890112916382088763958280 : Int) * 2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 + (58191908847816917210288749500660631759146553936114126320196639745678022291108511638294028132690621836980505536705951095100432086925698405660400390625 : Int) * 14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813) * (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) = (-7623471645909481771016441679293371093907658971100158253071379325510182328105002117087506128724639576161229577678294230291340361863257646449571282557162009312085 : Int) * 14494261102340018607310820872214338664233849432285136511735688864677450769053074073212882089892369475894454267228490943005659438085905813 * 2381484174736837176095949952372540795952498514855748639661438249926096146254738635336593446540978124270553249203866089308686238682244034566590165228710428409856 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) = N3.frac (-7623471645909481771016441679293371093907658971100158253071379325510182328105002117087506128724639576161229577678294230291340361863257646449571282557162009312085) (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821891487391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7623471645909481771016441679293371093907658971100158253071379325510182328105002117087506128724639576161229577678294230291340361863257646449571282557162009312085 : Int) * 821891487391 + (1 : Int) * 26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416) * (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) = (-7623471645877608553780353211330270195525284683911600066468958677643404572523653754518938831683889578991569745840129575481477187125521194748071018976811907988309 : Int) * 26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 * 821891487391 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) + ((q11EdgeS002G034082F02LogUp - q11EdgeS002G034082F02LogDown) / q11EdgeS002G034082F02LogDown)) = N3.frac (-7623471645877608553780353211330270195525284683911600066468958677643404572523653754518938831683889578991569745840129575481477187125521194748071018976811907988309) (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7623471645877608553780353211330270195525284683911600066468958677643404572523653754518938831683889578991569745840129575481477187125521194748071018976811907988309 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416) * (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 : Int) = (7931335031872326541587203526464829009654713787636556930074670399350947505631187871811198421401083938739678584830249548059288688580528798090300724786049549730350274072056633019 : Int) * 26196325922105208937055449476097948755477483663413235036275820749187057608802124988702527911950759366976085741242526982395548625504684380232491817515814712508416 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) + ((q11EdgeS002G034082F02LogUp - q11EdgeS002G034082F02LogDown) / q11EdgeS002G034082F02LogDown)) + ((q11EdgeS002G034082F02LogK : Rat) * L2.hi)) = N3.frac (7931335031872326541587203526464829009654713787636556930074670399350947505631187871811198421401083938739678584830249548059288688580528798090300724786049549730350274072056633019) (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490644736034 : Int) * 2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 ≤ (7931335031747195391148986146303545570773584958322299106419130043169977313182796533775720798307743137402210804544272225151623957789803224309683642988220653034384654118178318661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204151380131911945183196782840961391737464410087048048773521530546676185126071622976626432787131418713863654644336439481293356276158290199300163164987013592985022786946727936 rfl
  have hInt115 : (7931335031747195391148986146303545570773584958322299106419130043169977313182796533775720798307743137402210804544272225151623957789803224309683642988220653034384654118178318661 : Int) * 1099511627776 < ((3490644736034 : Int)+1) * 2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294124941479989236710671613545943206067318806714903839909398996833986504922348805175698998268963644207287100402749034761446190070952875823238195286457108007014977213053272063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) + ((q11EdgeS002G034082F02LogK : Rat) * L2.lo))) = N3.frac (3490644736034) 1099511627776 := root129_rdn_cert (3490644736034 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490644736090 : Int)-1) * 2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 < (7931335031872326541587203526464829009654713787636556930074670399350947505631187871811198421401083938739678584830249548059288688580528798090300724786049549730350274072056633019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382108595285274321887398279062175800155273018826029916610251658476971188509611479581280589177339958239021224283856854706121538822918084241481197246867293214716486778559135743 rfl
  have hInt119 : (7931335031872326541587203526464829009654713787636556930074670399350947505631187871811198421401083938739678584830249548059288688580528798090300724786049549730350274072056633019 : Int) * 1099511627776 ≤ (3490644736090 : Int) * 2498276321611901181893868396386904597804783216801951888682920527380662690048420428152325431056095062921150755047085474242739546347111166022538358451444121600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2116167726326626860006470117324728797649510197975921972072668868903691501538808948571044841878755104682129530763228619536618007524193081781057161204576828385283513221440864256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) + ((q11EdgeS002G034082F02LogUp - q11EdgeS002G034082F02LogDown) / q11EdgeS002G034082F02LogDown)) + ((q11EdgeS002G034082F02LogK : Rat) * L2.hi))) = N3.frac (3490644736090) 1099511627776 := root129_rup_cert (3490644736090 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082F02LogPositive.lo = N3.frac (1745322368017) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G034082F02LogPositive.hi = N3.frac (1745322368045) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490644736034 : Int) * 549755813888 = (1745322368017 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) + ((q11EdgeS002G034082F02LogK : Rat) * L2.lo))) = q11EdgeS002G034082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490644736090 : Int) * 549755813888 = (1745322368045 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082F02LogY * q11EdgeS002G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082F02LogY) * q11EdgeS002G034082F02LogP6) / ((1 : Rat) - (q11EdgeS002G034082F02LogY ^ 2))))) + ((q11EdgeS002G034082F02LogUp - q11EdgeS002G034082F02LogDown) / q11EdgeS002G034082F02LogDown)) + ((q11EdgeS002G034082F02LogK : Rat) * L2.hi))) = q11EdgeS002G034082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082F02LogValue : QI := ⟨((1745322368017 : Rat) / 549755813888), ((1745322368045 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082F02LogValue_exact : logI q11EdgeS002G034082F02LogArgument = q11EdgeS002G034082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082F02LogArgument q11EdgeS002G034082F02LogK q11EdgeS002G034082F02LogPositive q11EdgeS002G034082F02LogValue q11EdgeS002G034082F02LogK_exact q11EdgeS002G034082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F02LogArgument = N3.frac (2372314324592252610879150590153045628190921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (2372314324592252610879150590153045628190921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372314324592252610879150590153045628190920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F02LogPositive.lo = N3.frac (1745322368017) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G034082F02LogPositive.hi = N3.frac (1745322368045) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G034082F02LogValue.lo = N3.frac (1745322368017) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G034082F02LogValue.hi = N3.frac (1745322368045) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745322368017 : Int) * 549755813888 = (1745322368017 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G034082F02LogPositive.lo = q11EdgeS002G034082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745322368045 : Int) * 549755813888 = (1745322368045 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G034082F02LogPositive.hi = q11EdgeS002G034082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082F02AtanMagnitude : Rat := ((1538942574786449757661 : Rat) / 63008539912500000000)
def q11EdgeS002G034082F02AtanReduced : Rat := ((63008539912500000000 : Rat) / 1538942574786449757661)
def q11EdgeS002G034082F02AtanRatio : Rat := ((63008539912500000000 : Rat) / 1538942574786449757661)
def q11EdgeS002G034082F02AtanDown : Rat := ((22508514423 : Rat) / 549755813888)
def q11EdgeS002G034082F02AtanUp : Rat := ((45017028847 : Rat) / 1099511627776)
def q11EdgeS002G034082F02AtanIndex : Nat := 0
theorem q11EdgeS002G034082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082F02AtanArgument = q11EdgeS002G034082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082F02AtanArgument = N3.frac (1538942574786449757661) (63008539912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (0 : Int) * 63008539912500000000 ≤ (1538942574786449757661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538942574786449757661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082F02AtanMagnitude = N3.frac (1538942574786449757661) (63008539912500000000) := rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1538942574786449757661 : Int) * 63008539912500000000 = (1538942574786449757661 : Int) * 63008539912500000000 := rfl
  have hBridge11 : q11EdgeS002G034082F02AtanArgument = q11EdgeS002G034082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082F02AtanMagnitude = q11EdgeS002G034082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G034082F02AtanMagnitude = N3.frac (1538942574786449757661) (63008539912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (1 : Int) * 63008539912500000000 < (1538942574786449757661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475934034873949757660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63008539912500000000 * (1538942574786449757661 : Int) = (63008539912500000000 : Int) * 1 * (1538942574786449757661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082F02AtanMagnitude) = N3.frac (63008539912500000000) (1538942574786449757661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082F02AtanReduced = N3.frac (63008539912500000000) (1538942574786449757661) := rfl
  have hInt14 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63008539912500000000 : Int) * 1538942574786449757661 = (63008539912500000000 : Int) * 1538942574786449757661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082F02AtanMagnitude) = q11EdgeS002G034082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082F02AtanIndex_exact : atIdx q11EdgeS002G034082F02AtanReduced = q11EdgeS002G034082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G034082F02AtanReduced = N3.frac (63008539912500000000) (1538942574786449757661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1538942574786449757661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538942574786449757660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63008539912500000000 : Int) * 8 < (1 : Int) * 1538942574786449757661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034874255486449757660 rfl
  have hBridge13 : q11EdgeS002G034082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082F02AtanIndex]
theorem q11EdgeS002G034082F02AtanRatio_exact : (q11EdgeS002G034082F02AtanReduced - (q11EdgeS002G034082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082F02AtanReduced * ((q11EdgeS002G034082F02AtanIndex : Rat) / 4)) = q11EdgeS002G034082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G034082F02AtanReduced = N3.frac (63008539912500000000) (1538942574786449757661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63008539912500000000 : Int) * 1 - (0 : Int) * 1538942574786449757661) * (1538942574786449757661 : Int) = (63008539912500000000 : Int) * 1538942574786449757661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082F02AtanReduced - ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (63008539912500000000) (1538942574786449757661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63008539912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1538942574786449757661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082F02AtanReduced * ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082F02AtanReduced * ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63008539912500000000 : Int) * 1 * (1538942574786449757661 : Int) = (63008539912500000000 : Int) * 1538942574786449757661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F02AtanReduced - ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F02AtanReduced * ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63008539912500000000) (1538942574786449757661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082F02AtanRatio = N3.frac (63008539912500000000) (1538942574786449757661) := rfl
  have hInt35 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1538942574786449757661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63008539912500000000 : Int) * 1538942574786449757661 = (63008539912500000000 : Int) * 1538942574786449757661 := rfl
  have hBridge38 : ((q11EdgeS002G034082F02AtanReduced - ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082F02AtanReduced * ((q11EdgeS002G034082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082F02AtanDown_exact : rdn q11EdgeS002G034082F02AtanRatio = q11EdgeS002G034082F02AtanDown := by
  have hBridge1 : q11EdgeS002G034082F02AtanRatio = N3.frac (63008539912500000000) (1538942574786449757661) := rfl
  have hInt2 : 0 < (1538942574786449757661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45017028846 : Int) * 1538942574786449757661 ≤ (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1482818579045053510794 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 < ((45017028846 : Int)+1) * 1538942574786449757661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56123995741396246866 rfl
  have hBridge5 : (rdn q11EdgeS002G034082F02AtanRatio) = N3.frac (45017028846) 1099511627776 := root129_rdn_cert (45017028846 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45017028846 : Int) * 549755813888 = (22508514423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082F02AtanRatio) = q11EdgeS002G034082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082F02AtanUp_exact : rup q11EdgeS002G034082F02AtanRatio = q11EdgeS002G034082F02AtanUp := by
  have hBridge1 : q11EdgeS002G034082F02AtanRatio = N3.frac (63008539912500000000) (1538942574786449757661) := rfl
  have hInt2 : 0 < (1538942574786449757661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45017028847 : Int)-1) * 1538942574786449757661 < (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1482818579045053510793 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 ≤ (45017028847 : Int) * 1538942574786449757661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56123995741396246867 rfl
  have hBridge5 : (rup q11EdgeS002G034082F02AtanRatio) = N3.frac (45017028847) 1099511627776 := root129_rup_cert (45017028847 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082F02AtanUp = N3.frac (45017028847) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45017028847 : Int) * 1099511627776 = (45017028847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082F02AtanRatio) = q11EdgeS002G034082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082F02AtanH0 : Rat := ((970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G034082F02AtanH1 : Rat := ((3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G034082F02AtanH2 : Rat := ((2123195908126344835712277246878035508082746513838574431575111736059303693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G034082F02AtanH3 : Rat := ((1003474141498353222557957957815022302969867601255 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G034082F02AtanH4 : Rat := ((3319986304946456639235623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G034082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082F02AtanP1 : Rat := ((506633221530399022929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G034082F02AtanP2 : Rat := ((256677221158270372084867372142037867739041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G034082F02AtanP3 : Rat := ((130041207448885216708702293127549245287291048136766876747471089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G034082F02AtanP4 : Rat := ((65883195861531639571808977149864559462413205354706781125670738812357304077275599681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G034082F02AtanP5 : Rat := ((33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G034082F02AtanP6 : Rat := ((16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G034082F02AtanH6_exact : hsum (-q11EdgeS002G034082F02AtanDown ^ 2) 6 0 = q11EdgeS002G034082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge8 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (-506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082F02AtanH5_exact : hsum (-q11EdgeS002G034082F02AtanDown ^ 2) 5 1 = q11EdgeS002G034082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge8 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (-506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-506633221530399022929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH6)) = q11EdgeS002G034082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F02AtanDown ^ 2) 5 0 q11EdgeS002G034082F02AtanH6 q11EdgeS002G034082F02AtanH5 q11EdgeS002G034082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_165fd73d713ad209 : q11EdgeS002G034082F02AtanH4 = N3.frac (3319986304946456639235623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanH4_exact : hsum (-q11EdgeS002G034082F02AtanDown ^ 2) 4 2 = q11EdgeS002G034082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge8 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (-506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F02AtanH4 = N3.frac (3319986304946456639235623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_165fd73d713ad209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-506633221530399022929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-506633221530399022929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH5) = N3.frac (-506633221530399022929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-506633221530399022929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319986304946456639235623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH5)) = N3.frac (3319986304946456639235623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319986304946456639235623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319986304946456639235623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH5)) = q11EdgeS002G034082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F02AtanDown ^ 2) 4 1 q11EdgeS002G034082F02AtanH5 q11EdgeS002G034082F02AtanH4 q11EdgeS002G034082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dfdbb279d840a6d4 : q11EdgeS002G034082F02AtanH3 = N3.frac (1003474141498353222557957957815022302969867601255) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanH3_exact : hsum (-q11EdgeS002G034082F02AtanDown ^ 2) 3 3 = q11EdgeS002G034082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge8 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (-506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F02AtanH3 = N3.frac (1003474141498353222557957957815022302969867601255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dfdbb279d840a6d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F02AtanH4 = N3.frac (3319986304946456639235623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_165fd73d713ad209
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-506633221530399022929 : Int) * (3319986304946456639235623 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-186890595234647672439337811060324720512288863 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH4) = N3.frac (-186890595234647672439337811060324720512288863) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-186890595234647672439337811060324720512288863 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003474141498353222557957957815022302969867601255 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH4)) = N3.frac (1003474141498353222557957957815022302969867601255) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003474141498353222557957957815022302969867601255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003474141498353222557957957815022302969867601255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH4)) = q11EdgeS002G034082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F02AtanDown ^ 2) 3 2 q11EdgeS002G034082F02AtanH4 q11EdgeS002G034082F02AtanH3 q11EdgeS002G034082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1364b972981b2ee6 : q11EdgeS002G034082F02AtanH2 = N3.frac (2123195908126344835712277246878035508082746513838574431575111736059303693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanH2_exact : hsum (-q11EdgeS002G034082F02AtanDown ^ 2) 2 4 = q11EdgeS002G034082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge8 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (-506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F02AtanH2 = N3.frac (2123195908126344835712277246878035508082746513838574431575111736059303693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1364b972981b2ee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F02AtanH3 = N3.frac (1003474141498353222557957957815022302969867601255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dfdbb279d840a6d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-506633221530399022929 : Int) * (1003474141498353222557957957815022302969867601255 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-508393337029762163525511740657666254439009917980925482989144974175895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH3) = N3.frac (-508393337029762163525511740657666254439009917980925482989144974175895) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-508393337029762163525511740657666254439009917980925482989144974175895 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123195908126344835712277246878035508082746513838574431575111736059303693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH3)) = N3.frac (2123195908126344835712277246878035508082746513838574431575111736059303693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123195908126344835712277246878035508082746513838574431575111736059303693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123195908126344835712277246878035508082746513838574431575111736059303693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH3)) = q11EdgeS002G034082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F02AtanDown ^ 2) 2 3 q11EdgeS002G034082F02AtanH3 q11EdgeS002G034082F02AtanH2 q11EdgeS002G034082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_153457892712b1a8 : q11EdgeS002G034082F02AtanH1 = N3.frac (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanH1_exact : hsum (-q11EdgeS002G034082F02AtanDown ^ 2) 1 5 = q11EdgeS002G034082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge8 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (-506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F02AtanH1 = N3.frac (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_153457892712b1a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F02AtanH2 = N3.frac (2123195908126344835712277246878035508082746513838574431575111736059303693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1364b972981b2ee6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-506633221530399022929 : Int) * (2123195908126344835712277246878035508082746513838574431575111736059303693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1075681582874211194230691002776748201126001549950614871339903818012307708281640768567281376797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH2) = N3.frac (-1075681582874211194230691002776748201126001549950614871339903818012307708281640768567281376797) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1075681582874211194230691002776748201126001549950614871339903818012307708281640768567281376797 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH2)) = N3.frac (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH2)) = q11EdgeS002G034082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F02AtanDown ^ 2) 1 4 q11EdgeS002G034082F02AtanH2 q11EdgeS002G034082F02AtanH1 q11EdgeS002G034082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78afb70dee3a67a5 : q11EdgeS002G034082F02AtanH0 = N3.frac (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanH0_exact : hsum (-q11EdgeS002G034082F02AtanDown ^ 2) 0 6 = q11EdgeS002G034082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge8 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (-506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082F02AtanH0 = N3.frac (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78afb70dee3a67a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082F02AtanH1 = N3.frac (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_153457892712b1a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-506633221530399022929 : Int) * (3209097208491808545019196039785722740248345593425582985189148331559848211349946529877268481926569 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-541945085647471846382211816815133183585473073290059499050275138293824402300102064799017731074511749016669431041766867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH1) = N3.frac (-541945085647471846382211816815133183585473073290059499050275138293824402300102064799017731074511749016669431041766867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-541945085647471846382211816815133183585473073290059499050275138293824402300102064799017731074511749016669431041766867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH1)) = N3.frac (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082F02AtanDown ^ 2)) * q11EdgeS002G034082F02AtanH1)) = q11EdgeS002G034082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082F02AtanDown ^ 2) 0 5 q11EdgeS002G034082F02AtanH1 q11EdgeS002G034082F02AtanH0 q11EdgeS002G034082F02AtanH1_exact hBridge33
theorem q11EdgeS002G034082F02AtanP0_exact : (q11EdgeS002G034082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e2fe5408ec478eb6 : q11EdgeS002G034082F02AtanP1 = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanP1_exact : (q11EdgeS002G034082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G034082F02AtanP1 = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2fe5408ec478eb6
  have hBridge2 : q11EdgeS002G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge10 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (506633221530399022929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02AtanP0 * (q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506633221530399022929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (506633221530399022929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F02AtanP0 * (q11EdgeS002G034082F02AtanDown ^ 2)) = q11EdgeS002G034082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02AtanDown ^ 2) 0 q11EdgeS002G034082F02AtanP0 q11EdgeS002G034082F02AtanP1 q11EdgeS002G034082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b3892d7030888a1b : q11EdgeS002G034082F02AtanP2 = N3.frac (256677221158270372084867372142037867739041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanP2_exact : (q11EdgeS002G034082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G034082F02AtanP2 = N3.frac (256677221158270372084867372142037867739041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3892d7030888a1b
  have hBridge2 : q11EdgeS002G034082F02AtanP1 = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2fe5408ec478eb6
  have hBridge3 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge10 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506633221530399022929 : Int) * (506633221530399022929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (256677221158270372084867372142037867739041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02AtanP1 * (q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (256677221158270372084867372142037867739041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256677221158270372084867372142037867739041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (256677221158270372084867372142037867739041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F02AtanP1 * (q11EdgeS002G034082F02AtanDown ^ 2)) = q11EdgeS002G034082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02AtanDown ^ 2) 1 q11EdgeS002G034082F02AtanP1 q11EdgeS002G034082F02AtanP2 q11EdgeS002G034082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c919b6ffbfb0a3c9 : q11EdgeS002G034082F02AtanP3 = N3.frac (130041207448885216708702293127549245287291048136766876747471089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanP3_exact : (q11EdgeS002G034082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G034082F02AtanP3 = N3.frac (130041207448885216708702293127549245287291048136766876747471089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c919b6ffbfb0a3c9
  have hBridge2 : q11EdgeS002G034082F02AtanP2 = N3.frac (256677221158270372084867372142037867739041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3892d7030888a1b
  have hBridge3 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge10 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256677221158270372084867372142037867739041 : Int) * (506633221530399022929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (130041207448885216708702293127549245287291048136766876747471089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02AtanP2 * (q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (130041207448885216708702293127549245287291048136766876747471089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130041207448885216708702293127549245287291048136766876747471089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (130041207448885216708702293127549245287291048136766876747471089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F02AtanP2 * (q11EdgeS002G034082F02AtanDown ^ 2)) = q11EdgeS002G034082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02AtanDown ^ 2) 2 q11EdgeS002G034082F02AtanP2 q11EdgeS002G034082F02AtanP3 q11EdgeS002G034082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fdc4b159cc33329d : q11EdgeS002G034082F02AtanP4 = N3.frac (65883195861531639571808977149864559462413205354706781125670738812357304077275599681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanP4_exact : (q11EdgeS002G034082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G034082F02AtanP4 = N3.frac (65883195861531639571808977149864559462413205354706781125670738812357304077275599681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdc4b159cc33329d
  have hBridge2 : q11EdgeS002G034082F02AtanP3 = N3.frac (130041207448885216708702293127549245287291048136766876747471089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c919b6ffbfb0a3c9
  have hBridge3 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge10 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130041207448885216708702293127549245287291048136766876747471089 : Int) * (506633221530399022929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (65883195861531639571808977149864559462413205354706781125670738812357304077275599681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02AtanP3 * (q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (65883195861531639571808977149864559462413205354706781125670738812357304077275599681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65883195861531639571808977149864559462413205354706781125670738812357304077275599681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (65883195861531639571808977149864559462413205354706781125670738812357304077275599681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F02AtanP3 * (q11EdgeS002G034082F02AtanDown ^ 2)) = q11EdgeS002G034082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02AtanDown ^ 2) 3 q11EdgeS002G034082F02AtanP3 q11EdgeS002G034082F02AtanP4 q11EdgeS002G034082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e3f58a1d93ef075e : q11EdgeS002G034082F02AtanP5 = N3.frac (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanP5_exact : (q11EdgeS002G034082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G034082F02AtanP5 = N3.frac (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3f58a1d93ef075e
  have hBridge2 : q11EdgeS002G034082F02AtanP4 = N3.frac (65883195861531639571808977149864559462413205354706781125670738812357304077275599681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdc4b159cc33329d
  have hBridge3 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge10 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65883195861531639571808977149864559462413205354706781125670738812357304077275599681 : Int) * (506633221530399022929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02AtanP4 * (q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F02AtanP4 * (q11EdgeS002G034082F02AtanDown ^ 2)) = q11EdgeS002G034082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02AtanDown ^ 2) 4 q11EdgeS002G034082F02AtanP4 q11EdgeS002G034082F02AtanP5 q11EdgeS002G034082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c55d4c6af6877439 : q11EdgeS002G034082F02AtanP6 = N3.frac (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanP6_exact : (q11EdgeS002G034082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G034082F02AtanP6 = N3.frac (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c55d4c6af6877439
  have hBridge2 : q11EdgeS002G034082F02AtanP5 = N3.frac (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3f58a1d93ef075e
  have hBridge3 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22508514423 : Int) * (22508514423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (506633221530399022929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082F02AtanDown ^ 2) = (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanDown) := pow_two q11EdgeS002G034082F02AtanDown
  have hBridge10 : (q11EdgeS002G034082F02AtanDown ^ 2) = N3.frac (506633221530399022929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33378615764046027262072960896458154887507480205338529652844079770300714193386441924915128484054944085649 : Int) * (506633221530399022929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082F02AtanP5 * (q11EdgeS002G034082F02AtanDown ^ 2)) = N3.frac (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082F02AtanP5 * (q11EdgeS002G034082F02AtanDown ^ 2)) = q11EdgeS002G034082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082F02AtanDown ^ 2) 5 q11EdgeS002G034082F02AtanP5 q11EdgeS002G034082F02AtanP6 q11EdgeS002G034082F02AtanP5_exact hBridge19
def q11EdgeS002G034082F02AtanSeries : QI := ⟨((85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Rat) / (5005 * 2 ^ 507)), ((85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G034082F02AtanShifted : QI := ⟨((85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Rat) / (5005 * 2 ^ 507)), ((85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G034082F02AtanPositive : QI := ⟨((61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G034082F02AtanValue : QI := ⟨((6570769243 : Rat) / 4294967296), ((841058463105 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1f525bce037ed3c2 : q11EdgeS002G034082F02AtanSeries.lo = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_132d154c63effbb0 : q11EdgeS002G034082F02AtanSeries.hi = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanSeries_exact : atser q11EdgeS002G034082F02AtanRatio = q11EdgeS002G034082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082F02AtanRatio q11EdgeS002G034082F02AtanDown q11EdgeS002G034082F02AtanUp q11EdgeS002G034082F02AtanH0 q11EdgeS002G034082F02AtanP6 q11EdgeS002G034082F02AtanSeries
    q11EdgeS002G034082F02AtanDown_exact q11EdgeS002G034082F02AtanUp_exact q11EdgeS002G034082F02AtanH0_exact q11EdgeS002G034082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F02AtanDown = N3.frac (22508514423) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G034082F02AtanUp = N3.frac (45017028847) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082F02AtanH0 = N3.frac (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78afb70dee3a67a5
  have hBridge7 : q11EdgeS002G034082F02AtanP6 = N3.frac (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c55d4c6af6877439
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22508514423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22508514423 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22508514423 : Int) * (970323487593512495944173336250723510973579302550978546399195674342320760047391167400448502789289809640458644250118179373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (21840540215474237576190154541811438890934008503402981304389870551533337866819026254955802541701485410219187838438811059871671596779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanH0) = N3.frac (21840540215474237576190154541811438890934008503402981304389870551533337866819026254955802541701485410219187838438811059871671596779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22508514423 : Int) * (16910715634763999972010364983567237980966236647092514082514772362354384446545423530832242846196389592280492044408956890845921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (380635086768337093571166896538117334084851937047113014241614365828615444552354538068381123297050005828372544643115762687990649499218583 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanP6) = N3.frac (380635086768337093571166896538117334084851937047113014241614365828615444552354538068381123297050005828372544643115762687990649499218583) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (380635086768337093571166896538117334084851937047113014241614365828615444552354538068381123297050005828372544643115762687990649499218583 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (380635086768337093571166896538117334084851937047113014241614365828615444552354538068381123297050005828372544643115762687990649499218583 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanP6) / (13 : Rat)) = N3.frac (380635086768337093571166896538117334084851937047113014241614365828615444552354538068381123297050005828372544643115762687990649499218583) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21840540215474237576190154541811438890934008503402981304389870551533337866819026254955802541701485410219187838438811059871671596779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (380635086768337093571166896538117334084851937047113014241614365828615444552354538068381123297050005828372544643115762687990649499218583 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanH0) - ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanP6) / (13 : Rat))) = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21840540215474237576190154541811438890934008503402981304389870551533337866819026254955802541701485410219187838438811059871671596779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (380635086768337093571166896538117334084851937047113014241614365828615444552354538068381123297050005828372544643115762687990649499218583 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85811677187660002761197773670739481245070618957960328686033672732291383008137433241918418118396355115121974388257701013930360720085768900395945081436427543 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanH0) + ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanP6) / (13 : Rat))) = N3.frac (85811677187660002761197773670739481245070618957960328686033672732291383008137433241918418118396355115121974388257701013930360720085768900395945081436427543) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45017028847 : Int) * 549755813888 - (22508514423 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G034082F02AtanUp - q11EdgeS002G034082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((85811677187660002761197773670739481245070618957960328686033672732291383008137433241918418118396355115121974388257701013930360720085768900395945081436427543 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanH0) + ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F02AtanUp - q11EdgeS002G034082F02AtanDown)) = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082F02AtanSeries.lo = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f525bce037ed3c2
  have hBridge52 : q11EdgeS002G034082F02AtanSeries.hi = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_132d154c63effbb0
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanH0) - ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanP6) / (13 : Rat))) = q11EdgeS002G034082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanH0) + ((q11EdgeS002G034082F02AtanDown * q11EdgeS002G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G034082F02AtanUp - q11EdgeS002G034082F02AtanDown)) = q11EdgeS002G034082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a01851c7dc2e9027 : q11EdgeS002G034082F02AtanShifted.lo = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a408f43f4959d91 : q11EdgeS002G034082F02AtanShifted.hi = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanShifted_exact : atanS q11EdgeS002G034082F02AtanReduced = q11EdgeS002G034082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082F02AtanReduced q11EdgeS002G034082F02AtanRatio q11EdgeS002G034082F02AtanIndex q11EdgeS002G034082F02AtanSeries q11EdgeS002G034082F02AtanShifted
    q11EdgeS002G034082F02AtanIndex_exact q11EdgeS002G034082F02AtanRatio_exact q11EdgeS002G034082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F02AtanSeries.lo = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f525bce037ed3c2
  have hBridge5 : q11EdgeS002G034082F02AtanSeries.hi = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_132d154c63effbb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082F02AtanSeries.lo) = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082F02AtanSeries.hi) = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082F02AtanShifted.lo = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a01851c7dc2e9027
  have hBridge17 : q11EdgeS002G034082F02AtanShifted.hi = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a408f43f4959d91
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082F02AtanSeries.lo) = q11EdgeS002G034082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082F02AtanSeries.hi) = q11EdgeS002G034082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3ffc0f95291c4e49 : q11EdgeS002G034082F02AtanPositive.lo = N3.frac (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f2f46b83c90b412 : q11EdgeS002G034082F02AtanPositive.hi = N3.frac (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082F02AtanPositive_exact : atanP q11EdgeS002G034082F02AtanMagnitude = q11EdgeS002G034082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082F02AtanMagnitude q11EdgeS002G034082F02AtanReduced q11EdgeS002G034082F02AtanShifted q11EdgeS002G034082F02AtanPositive
    q11EdgeS002G034082F02AtanReduced_exact q11EdgeS002G034082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F02AtanMagnitude = N3.frac (1538942574786449757661) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (1 : Int) * 63008539912500000000 < (1538942574786449757661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475934034873949757660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082F02AtanShifted.lo = N3.frac (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a01851c7dc2e9027
  have hBridge24 : q11EdgeS002G034082F02AtanShifted.hi = N3.frac (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a408f43f4959d91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (85811677189567272230720666873628262267423499495102874304202395951291636985545268392405835956372689593373045837922609923874530659977335931435354000864892183 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F02AtanShifted.hi) = N3.frac (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (85811677187660002468108756859119919195272108623609981440697681206014362042094371553884525813083360802468509449529196526083501344886631630643144967038118633 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F02AtanShifted.lo) = N3.frac (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082F02AtanPositive.lo = N3.frac (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ffc0f95291c4e49
  have hBridge46 : q11EdgeS002G034082F02AtanPositive.hi = N3.frac (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f2f46b83c90b412
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082F02AtanShifted.hi) = q11EdgeS002G034082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082F02AtanShifted.lo) = q11EdgeS002G034082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082F02AtanValue_exact : atanI q11EdgeS002G034082F02AtanArgument = q11EdgeS002G034082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082F02AtanArgument q11EdgeS002G034082F02AtanMagnitude q11EdgeS002G034082F02AtanPositive q11EdgeS002G034082F02AtanValue
    q11EdgeS002G034082F02AtanMagnitude_exact q11EdgeS002G034082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F02AtanArgument = N3.frac (1538942574786449757661) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (0 : Int) * 63008539912500000000 ≤ (1538942574786449757661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538942574786449757661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082F02AtanPositive.lo = N3.frac (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ffc0f95291c4e49
  have hBridge10 : q11EdgeS002G034082F02AtanPositive.hi = N3.frac (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f2f46b83c90b412
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1682116926208 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12638751505303352711665734367584707545749226178977494243981740894402007988364936246280974881476039236199829049865053019619177071432237292017057708488371749133473697234944 rfl
  have hInt13 : (61192517424103060023602197099908310920848555048575804234310870307454692468614600922918029550867084086868686516520073088604021326380117328936629066731862171717030625358469 : Int) * 1099511627776 < ((1682116926208 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27359588320185392550580394618309173696546412103360248117746465397885955026784956691196483155855870691876801453207305758215618751351347649955377058564428250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G034082F02AtanPositive.lo) = N3.frac (1682116926208) 1099511627776 := root129_rdn_cert (1682116926208 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1682116926210 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12638757871718729206185302676475409388959407977060698791321170497916850564832788655592260030764262677711147791867976790287303151443571466730404515335943023354471207927807 rfl
  have hInt17 : (61192517424139438307543413278987772299140212307722896261362511057331905375969409267736275360802325448965599418362795973620972878612632754051240382458992177382398170287483 : Int) * 1099511627776 ≤ (1682116926210 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27359581953770016056060826309418471853336230305277043570407035794371112450317104281885198006567647250365482711204381987547492671340013475242030251716856976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G034082F02AtanPositive.hi) = N3.frac (1682116926210) 1099511627776 := root129_rup_cert (1682116926210 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082F02AtanValue.lo = N3.frac (6570769243) (4294967296) := rfl
  have hBridge20 : q11EdgeS002G034082F02AtanValue.hi = N3.frac (841058463105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682116926208 : Int) * 4294967296 = (6570769243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082F02AtanPositive.lo) = q11EdgeS002G034082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682116926210 : Int) * 549755813888 = (841058463105 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082F02AtanPositive.hi) = q11EdgeS002G034082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082F02 : EV := ⟨⟨((3492456401155 : Rat) / 1099511627776), ((3492456401293 : Rat) / 1099511627776)⟩, ⟨((1745322368017 : Rat) / 1099511627776), ((1745322368045 : Rat) / 1099511627776)⟩, ⟨((6570769243 : Rat) / 4294967296), ((841058463105 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G034082F02AtU_exact : edge q11EdgeS002G034082F02U q11EdgeS002G034082Y = q11EdgeS002G034082F02 := by
  refine q11Edge082_exact q11EdgeS002G034082F02U q11EdgeS002G034082Y q11EdgeS002G034082F02LogArgument q11EdgeS002G034082F02AtanArgument q11EdgeS002G034082F02LogValue q11EdgeS002G034082F02AtanValue q11EdgeS002G034082F02
    q11EdgeS002G034082F02LogArgument_exact q11EdgeS002G034082F02AtanArgument_exact q11EdgeS002G034082F02LogValue_exact q11EdgeS002G034082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082F02U = N3.frac (1538942574786449757661) (314922578426440445000) := rfl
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
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (1538942574786449757661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538942574786449757661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082F02LogValue.lo = N3.frac (1745322368017) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G034082F02LogValue.hi = N3.frac (1745322368045) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1745322368017 : Int) * (1099511627776 : Int) = (1745322368017 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.lo) = N3.frac (1745322368017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745322368045 : Int) * (1099511627776 : Int) = (1745322368045 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.hi) = N3.frac (1745322368045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082F02AtanValue.lo = N3.frac (6570769243) (4294967296) := rfl
  have hBridge37 : q11EdgeS002G034082F02AtanValue.hi = N3.frac (841058463105) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1745322368017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645810740241 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.lo) - (1 : Rat)) = N3.frac (645810740241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1538942574786449757661 : Int) * (645810740241 : Int) * (346261036829070554359471800320000 : Int) = (993865643411227620491405470736301 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.lo) - (1 : Rat))) = N3.frac (993865643411227620491405470736301) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8453638594459730331041792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (6570769243 : Int) * (8453638594459730331041792 : Int) = (2587591100646205695234375 : Int) * 62984515685288089 * 4294967296 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.lo) = N3.frac (2587591100646205695234375) (8453638594459730331041792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8453638594459730331041792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((993865643411227620491405470736301 : Int) * 8453638594459730331041792 + (2587591100646205695234375 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (1099853374893696205768205470736301 : Int) * 346261036829070554359471800320000 * 8453638594459730331041792 := rfl
  have hBridge57 : ((q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.lo)) = N3.frac (1099853374893696205768205470736301) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745322368045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645810740269 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.hi) - (1 : Rat)) = N3.frac (645810740269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1538942574786449757661 : Int) * (645810740269 : Int) * (346261036829070554359471800320000 : Int) = (993865643454318012585426063950809 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.hi) - (1 : Rat))) = N3.frac (993865643454318012585426063950809) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (841058463105 : Int) * (1082065740090845482373349376 : Int) = (331211660883108132364453125 : Int) * 62984515685288089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.hi) = N3.frac (331211660883108132364453125) (1082065740090845482373349376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((993865643454318012585426063950809 : Int) * 1082065740090845482373349376 + (331211660883108132364453125 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (1099853374936912614942051063950809 : Int) * 346261036829070554359471800320000 * 1082065740090845482373349376 := rfl
  have hBridge77 : ((q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.hi)) = N3.frac (1099853374936912614942051063950809) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3492456401155 : Int) * 346261036829070554359471800320000 ≤ (1099853374893696205768205470736301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40425003572957743402668393496576 rfl
  have hInt80 : (1099853374893696205768205470736301 : Int) * 1099511627776 < ((3492456401155 : Int)+1) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305836033256112810956803406823423 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.lo))) = N3.frac (3492456401155) 1099511627776 := root129_rdn_cert (3492456401155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3492456401293 : Int)-1) * 346261036829070554359471800320000 < (1099853374936912614942051063950809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119607355358919357123063168630783 rfl
  have hInt84 : (1099853374936912614942051063950809 : Int) * 1099511627776 ≤ (3492456401293 : Int) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226653681470151197236408631689216 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.hi))) = N3.frac (3492456401293) 1099511627776 := root129_rup_cert (3492456401293 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082F02.g.lo = N3.frac (3492456401155) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3492456401155 : Int) * 1099511627776 = (3492456401155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.lo))) = q11EdgeS002G034082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082F02.g.hi = N3.frac (3492456401293) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3492456401293 : Int) * 1099511627776 = (3492456401293 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082F02AtanValue.hi))) = q11EdgeS002G034082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082F02.l.lo = N3.frac (1745322368017) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1745322368017 : Int) * 1099511627776 = (1745322368017 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.lo) = q11EdgeS002G034082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082F02.l.hi = N3.frac (1745322368045) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745322368045 : Int) * 1099511627776 = (1745322368045 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082F02LogValue.hi) = q11EdgeS002G034082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082F02.a.lo = N3.frac (6570769243) (4294967296) := rfl
  have hInt107 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6570769243 : Int) * 4294967296 = (6570769243 : Int) * 4294967296 := rfl
  have hBridge110 : q11EdgeS002G034082F02AtanValue.lo = q11EdgeS002G034082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082F02.a.hi = N3.frac (841058463105) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841058463105 : Int) * 549755813888 = (841058463105 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G034082F02AtanValue.hi = q11EdgeS002G034082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082F02_exact : edge (q11EdgeS002G034082X + frequencyEdge 2) q11EdgeS002G034082Y = q11EdgeS002G034082F02 := by
  rw [q11EdgeS002G034082F02U_exact]
  exact q11EdgeS002G034082F02AtU_exact

end Li2Lean.P0.Q11Data
end
