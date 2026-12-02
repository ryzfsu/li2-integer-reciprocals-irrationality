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
def q11EdgeS002G034082P02U : Rat := ((594174839507128422661 : Rat) / 314922578426440445000)
def q11EdgeS002G034082P02LogArgument : Rat := ((357013816005226924538682740228633858320921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082P02AtanArgument : Rat := ((594174839507128422661 : Rat) / 63008539912500000000)
theorem q11EdgeS002G034082P02U_exact : q11EdgeS002G034082X - pinnedEdge 2 = q11EdgeS002G034082P02U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (16 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (594174839507128422661 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 2) = N3.frac (594174839507128422661) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P02U = N3.frac (594174839507128422661) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (594174839507128422661 : Int) * 314922578426440445000 = (594174839507128422661 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 2) = q11EdgeS002G034082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P02LogArgument_exact : q11EdgeS002G034082P02U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P02LogArgument := by
  have hBridge1 : q11EdgeS002G034082P02U = N3.frac (594174839507128422661) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594174839507128422661 : Int) * (594174839507128422661 : Int) * (99176230402757532787585873131798025000000 : Int) = (353043739903321819031026490228633858320921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082P02U * q11EdgeS002G034082P02U) = N3.frac (353043739903321819031026490228633858320921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02U ^ 2) = (q11EdgeS002G034082P02U * q11EdgeS002G034082P02U) := pow_two q11EdgeS002G034082P02U
  have hBridge8 : (q11EdgeS002G034082P02U ^ 2) = N3.frac (353043739903321819031026490228633858320921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((353043739903321819031026490228633858320921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (357013816005226924538682740228633858320921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P02U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (357013816005226924538682740228633858320921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P02LogArgument = N3.frac (357013816005226924538682740228633858320921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357013816005226924538682740228633858320921 : Int) * 99176230402757532787585873131798025000000 = (357013816005226924538682740228633858320921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082P02U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P02AtanArgument_exact : q11EdgeS002G034082P02U / q11EdgeS002G034082Y = q11EdgeS002G034082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P02U = N3.frac (594174839507128422661) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (594174839507128422661 : Int) * 62984515685288089 * (63008539912500000000 : Int) = (594174839507128422661 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P02U / q11EdgeS002G034082Y) = N3.frac (594174839507128422661) (63008539912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P02AtanArgument = N3.frac (594174839507128422661) (63008539912500000000) := rfl
  have hInt10 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (594174839507128422661 : Int) * 63008539912500000000 = (594174839507128422661 : Int) * 63008539912500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P02U / q11EdgeS002G034082Y) = q11EdgeS002G034082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P02LogK : Int := 2
def q11EdgeS002G034082P02LogDown : Rat := ((989503332553 : Rat) / 1099511627776)
def q11EdgeS002G034082P02LogUp : Rat := ((494751666277 : Rat) / 549755813888)
def q11EdgeS002G034082P02LogY : Rat := ((-110008295223 : Rat) / 2089014960329)
theorem q11EdgeS002G034082P02LogK_exact : logRed q11EdgeS002G034082P02LogArgument = q11EdgeS002G034082P02LogK := by
  have hBridge1 : q11EdgeS002G034082P02LogArgument = N3.frac (357013816005226924538682740228633858320921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (23472233488927612707503025363057477397481 : Int) * 357013816005226924538682740228633858320921 + (-84495161935643907819335685697948049485663 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P02LogArgument.num = (357013816005226924538682740228633858320921 : Int) ∧ q11EdgeS002G034082P02LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (23472233488927612707503025363057477397481) (-84495161935643907819335685697948049485663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 357013816005226924538682740228633858320921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (357013816005226924538682740228633858320921 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 357013816005226924538682740228633858320921 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (357013816005226924538682740228633858320921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (357013816005226924538682740228633858320921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P02LogArgument / pow2z (2 : Int)) = N3.frac (357013816005226924538682740228633858320921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (357013816005226924538682740228633858320921 : Int) * 3 ≤ (4 : Int) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515778238428439750985325749422866825037237 rfl
  have hBridge42 : (q11EdgeS002G034082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (396704921611030131150343492527192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396704921611030131150343492527192099999999 rfl
  have hInt45 : (2 : Int) * 396704921611030131150343492527192100000000 ≤ (357013816005226924538682740228633858320921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277631604793620511315361235631517374962763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 357013816005226924538682740228633858320921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G034082P02LogDown_exact : rdn (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK) = q11EdgeS002G034082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogArgument = N3.frac (357013816005226924538682740228633858320921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396704921611030131150343492527192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357013816005226924538682740228633858320921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (357013816005226924538682740228633858320921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK) = N3.frac (357013816005226924538682740228633858320921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396704921611030131150343492527192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (989503332553 : Int) * 396704921611030131150343492527192100000000 ≤ (357013816005226924538682740228633858320921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137473147227836261307737045528779605501696 rfl
  have hInt18 : (357013816005226924538682740228633858320921 : Int) * 1099511627776 < ((989503332553 : Int)+1) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259231774383193869842606446998412494498303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK)) = N3.frac (989503332553) 1099511627776 := root129_rdn_cert (989503332553 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P02LogDown = N3.frac (989503332553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989503332553 : Int) * 1099511627776 = (989503332553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK)) = q11EdgeS002G034082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P02LogUp_exact : rup (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK) = q11EdgeS002G034082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogArgument = N3.frac (357013816005226924538682740228633858320921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396704921611030131150343492527192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357013816005226924538682740228633858320921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (357013816005226924538682740228633858320921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK) = N3.frac (357013816005226924538682740228633858320921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396704921611030131150343492527192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((989503332554 : Int)-1) * 396704921611030131150343492527192100000000 < (357013816005226924538682740228633858320921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137473147227836261307737045528779605501695 rfl
  have hInt18 : (357013816005226924538682740228633858320921 : Int) * 1099511627776 ≤ (989503332554 : Int) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259231774383193869842606446998412494498304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK)) = N3.frac (989503332554) 1099511627776 := root129_rup_cert (989503332554 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P02LogUp = N3.frac (494751666277) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989503332554 : Int) * 549755813888 = (494751666277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P02LogArgument / pow2z q11EdgeS002G034082P02LogK)) = q11EdgeS002G034082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P02LogY_exact : logCoordinate q11EdgeS002G034082P02LogDown = q11EdgeS002G034082P02LogY := by
  have hBridge1 : q11EdgeS002G034082P02LogDown = N3.frac (989503332553) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((989503332553 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-110008295223 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P02LogDown - (1 : Rat)) = N3.frac (-110008295223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((989503332553 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2089014960329 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P02LogDown + (1 : Rat)) = N3.frac (2089014960329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-110008295223 : Int) * 1099511627776 * (2089014960329 : Int) = (-110008295223 : Int) * 1099511627776 * (2089014960329 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P02LogDown - (1 : Rat)) / (q11EdgeS002G034082P02LogDown + (1 : Rat))) = N3.frac (-110008295223) (2089014960329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P02LogDown = ((q11EdgeS002G034082P02LogDown - (1 : Rat)) / (q11EdgeS002G034082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P02LogDown = N3.frac (-110008295223) (2089014960329) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt23 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-110008295223 : Int) * 2089014960329 = (-110008295223 : Int) * 2089014960329 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P02LogDown = q11EdgeS002G034082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P02LogH0 : Rat := ((609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612 : Rat) / 609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385)
def q11EdgeS002G034082P02LogH1 : Rat := ((139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289 : Rat) / 418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955)
def q11EdgeS002G034082P02LogH2 : Rat := ((6412114663956200361324777819901996027410468726493638862240683739499423223392 : Rat) / 31997056668837049545812829627307300883012969726732635662126586809124215385585)
def q11EdgeS002G034082P02LogH3 : Rat := ((209940734889679645240728717127038015632519870195095 : Rat) / 1466415106106669615135928237631755701627741440304237)
def q11EdgeS002G034082P02LogH4 : Rat := ((48112734974422944403248212 : Rat) / 432034366943358970935035859)
def q11EdgeS002G034082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P02LogP1 : Rat := ((12101825017870724619729 : Rat) / 4363983504478373443788241)
def q11EdgeS002G034082P02LogP2 : Rat := ((146454168763161764261666609284188211656033441 : Rat) / 19044352027359345651115951138074749371788849874081)
def q11EdgeS002G034082P02LogP3 : Rat := ((1772362723509492237163724323799405763176228096769057780263232357489 : Rat) / 83109238100875453365747609421577404890942778510993858862666459244478481521)
def q11EdgeS002G034082P02LogP4 : Rat := ((21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481 : Rat) / 362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561)
def q11EdgeS002G034082P02LogP5 : Rat := ((259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649 : Rat) / 1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201)
def q11EdgeS002G034082P02LogP6 : Rat := ((3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121 : Rat) / 6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441)
theorem q11EdgeS002G034082P02LogH6_exact : hsum (q11EdgeS002G034082P02LogY ^ 2) 6 0 = q11EdgeS002G034082P02LogH6 := by
  have hBridge1 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt2 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge6 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge8 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P02LogH5_exact : hsum (q11EdgeS002G034082P02LogY ^ 2) 5 1 = q11EdgeS002G034082P02LogH5 := by
  have hBridge1 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt2 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge6 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge8 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12101825017870724619729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4363983504478373443788241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH6)) = q11EdgeS002G034082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 5 0 q11EdgeS002G034082P02LogH6 q11EdgeS002G034082P02LogH5 q11EdgeS002G034082P02LogH6_exact hBridge32
theorem q11EdgeS002G034082P02LogH4_exact : hsum (q11EdgeS002G034082P02LogY ^ 2) 4 2 = q11EdgeS002G034082P02LogH4 := by
  have hBridge1 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt2 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge6 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge8 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogH4 = N3.frac (48112734974422944403248212) (432034366943358970935035859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48003818549262107881670651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12101825017870724619729 : Int) * (1 : Int) * (48003818549262107881670651 : Int) = (12101825017870724619729 : Int) * 4363983504478373443788241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH5) = N3.frac (12101825017870724619729) (48003818549262107881670651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48003818549262107881670651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432034366943358970935035859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48003818549262107881670651 + (12101825017870724619729 : Int) * 9) * (432034366943358970935035859 : Int) = (48112734974422944403248212 : Int) * 9 * 48003818549262107881670651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH5)) = N3.frac (48112734974422944403248212) (432034366943358970935035859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432034366943358970935035859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432034366943358970935035859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48112734974422944403248212 : Int) * 432034366943358970935035859 = (48112734974422944403248212 : Int) * 432034366943358970935035859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH5)) = q11EdgeS002G034082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 4 1 q11EdgeS002G034082P02LogH5 q11EdgeS002G034082P02LogH4 q11EdgeS002G034082P02LogH5_exact hBridge32
theorem q11EdgeS002G034082P02LogH3_exact : hsum (q11EdgeS002G034082P02LogY ^ 2) 3 3 = q11EdgeS002G034082P02LogH3 := by
  have hBridge1 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt2 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge6 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge8 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogH3 = N3.frac (209940734889679645240728717127038015632519870195095) (1466415106106669615135928237631755701627741440304237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P02LogH4 = N3.frac (48112734974422944403248212) (432034366943358970935035859) := rfl
  have hInt19 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432034366943358970935035859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209487872300952802162275462518822243089677348614891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12101825017870724619729 : Int) * (48112734974422944403248212 : Int) * (209487872300952802162275462518822243089677348614891 : Int) = (64694655532406154064750658316538934691788797172 : Int) * 4363983504478373443788241 * 432034366943358970935035859 := rfl
  have hBridge23 : ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH4) = N3.frac (64694655532406154064750658316538934691788797172) (209487872300952802162275462518822243089677348614891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209487872300952802162275462518822243089677348614891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1466415106106669615135928237631755701627741440304237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209487872300952802162275462518822243089677348614891 + (64694655532406154064750658316538934691788797172 : Int) * 7) * (1466415106106669615135928237631755701627741440304237 : Int) = (209940734889679645240728717127038015632519870195095 : Int) * 7 * 209487872300952802162275462518822243089677348614891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH4)) = N3.frac (209940734889679645240728717127038015632519870195095) (1466415106106669615135928237631755701627741440304237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1466415106106669615135928237631755701627741440304237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1466415106106669615135928237631755701627741440304237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209940734889679645240728717127038015632519870195095 : Int) * 1466415106106669615135928237631755701627741440304237 = (209940734889679645240728717127038015632519870195095 : Int) * 1466415106106669615135928237631755701627741440304237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH4)) = q11EdgeS002G034082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 3 2 q11EdgeS002G034082P02LogH4 q11EdgeS002G034082P02LogH3 q11EdgeS002G034082P02LogH4_exact hBridge32
theorem q11EdgeS002G034082P02LogH2_exact : hsum (q11EdgeS002G034082P02LogY ^ 2) 2 4 = q11EdgeS002G034082P02LogH2 := by
  have hBridge1 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt2 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge6 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge8 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogH2 = N3.frac (6412114663956200361324777819901996027410468726493638862240683739499423223392) (31997056668837049545812829627307300883012969726732635662126586809124215385585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P02LogH3 = N3.frac (209940734889679645240728717127038015632519870195095) (1466415106106669615135928237631755701627741440304237) := rfl
  have hInt19 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1466415106106669615135928237631755701627741440304237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6399411333767409909162565925461460176602593945346527132425317361824843077117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12101825017870724619729 : Int) * (209940734889679645240728717127038015632519870195095 : Int) * (6399411333767409909162565925461460176602593945346527132425317361824843077117 : Int) = (2540666037758090432442378888107170161574956229422345963073275534916029255 : Int) * 4363983504478373443788241 * 1466415106106669615135928237631755701627741440304237 := rfl
  have hBridge23 : ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH3) = N3.frac (2540666037758090432442378888107170161574956229422345963073275534916029255) (6399411333767409909162565925461460176602593945346527132425317361824843077117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6399411333767409909162565925461460176602593945346527132425317361824843077117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31997056668837049545812829627307300883012969726732635662126586809124215385585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6399411333767409909162565925461460176602593945346527132425317361824843077117 + (2540666037758090432442378888107170161574956229422345963073275534916029255 : Int) * 5) * (31997056668837049545812829627307300883012969726732635662126586809124215385585 : Int) = (6412114663956200361324777819901996027410468726493638862240683739499423223392 : Int) * 5 * 6399411333767409909162565925461460176602593945346527132425317361824843077117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH3)) = N3.frac (6412114663956200361324777819901996027410468726493638862240683739499423223392) (31997056668837049545812829627307300883012969726732635662126586809124215385585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31997056668837049545812829627307300883012969726732635662126586809124215385585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31997056668837049545812829627307300883012969726732635662126586809124215385585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6412114663956200361324777819901996027410468726493638862240683739499423223392 : Int) * 31997056668837049545812829627307300883012969726732635662126586809124215385585 = (6412114663956200361324777819901996027410468726493638862240683739499423223392 : Int) * 31997056668837049545812829627307300883012969726732635662126586809124215385585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH3)) = q11EdgeS002G034082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 2 3 q11EdgeS002G034082P02LogH3 q11EdgeS002G034082P02LogH2 q11EdgeS002G034082P02LogH3_exact hBridge32
theorem q11EdgeS002G034082P02LogH1_exact : hsum (q11EdgeS002G034082P02LogY ^ 2) 1 5 = q11EdgeS002G034082P02LogH1 := by
  have hBridge1 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt2 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge6 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge8 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogH1 = N3.frac (139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289) (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P02LogH2 = N3.frac (6412114663956200361324777819901996027410468726493638862240683739499423223392) (31997056668837049545812829627307300883012969726732635662126586809124215385585) := rfl
  have hInt19 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31997056668837049545812829627307300883012969726732635662126586809124215385585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139634627494664617271716962908024383305661684686214798545121428727367612130305397031526749678903905985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12101825017870724619729 : Int) * (6412114663956200361324777819901996027410468726493638862240683739499423223392 : Int) * (139634627494664617271716962908024383305661684686214798545121428727367612130305397031526749678903905985 : Int) = (77598289657720879827376642665182945578650207300991898516897543759721206587864674180666830617500768 : Int) * 4363983504478373443788241 * 31997056668837049545812829627307300883012969726732635662126586809124215385585 := rfl
  have hBridge23 : ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH2) = N3.frac (77598289657720879827376642665182945578650207300991898516897543759721206587864674180666830617500768) (139634627494664617271716962908024383305661684686214798545121428727367612130305397031526749678903905985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139634627494664617271716962908024383305661684686214798545121428727367612130305397031526749678903905985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139634627494664617271716962908024383305661684686214798545121428727367612130305397031526749678903905985 + (77598289657720879827376642665182945578650207300991898516897543759721206587864674180666830617500768 : Int) * 3) * (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 : Int) = (139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289 : Int) * 3 * 139634627494664617271716962908024383305661684686214798545121428727367612130305397031526749678903905985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH2)) = N3.frac (139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289) (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289 : Int) * 418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 = (139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289 : Int) * 418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH2)) = q11EdgeS002G034082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 1 4 q11EdgeS002G034082P02LogH2 q11EdgeS002G034082P02LogH1 q11EdgeS002G034082P02LogH2_exact hBridge32
theorem q11EdgeS002G034082P02LogH0_exact : hsum (q11EdgeS002G034082P02LogY ^ 2) 0 6 = q11EdgeS002G034082P02LogH0 := by
  have hBridge1 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt2 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge6 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge8 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P02LogH0 = N3.frac (609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612) (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P02LogH1 = N3.frac (139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289) (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955) := rfl
  have hInt19 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12101825017870724619729 : Int) * (139867422363637779911199092836019932142397635308117774240672121358646775750068991054068750170756408289 : Int) * (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) = (564217023715120988068581052140309373003187777633991916256697909958328894877984436018363053811817213005180181112243129511227 : Int) * 4363983504478373443788241 * 418903882483993851815150888724073149916985054058644395635364286182102836390916191094580249036711717955 := rfl
  have hBridge23 : ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH1) = N3.frac (564217023715120988068581052140309373003187777633991916256697909958328894877984436018363053811817213005180181112243129511227) (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 + (564217023715120988068581052140309373003187777633991916256697909958328894877984436018363053811817213005180181112243129511227 : Int) * 1) * (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) = (609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612 : Int) * 1 * 609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH1)) = N3.frac (609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612) (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612 : Int) * 609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 = (609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612 : Int) * 609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P02LogY ^ 2) * q11EdgeS002G034082P02LogH1)) = q11EdgeS002G034082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 0 5 q11EdgeS002G034082P02LogH1 q11EdgeS002G034082P02LogH0 q11EdgeS002G034082P02LogH1_exact hBridge32
theorem q11EdgeS002G034082P02LogP0_exact : (q11EdgeS002G034082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P02LogP0 := by
  have hBridge1 : q11EdgeS002G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P02LogP1_exact : (q11EdgeS002G034082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P02LogP1 := by
  have hBridge1 : q11EdgeS002G034082P02LogP1 = N3.frac (12101825017870724619729) (4363983504478373443788241) := rfl
  have hBridge2 : q11EdgeS002G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt4 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge8 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge10 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12101825017870724619729 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 1 * 4363983504478373443788241 := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogP0 * (q11EdgeS002G034082P02LogY ^ 2)) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12101825017870724619729 : Int) * 4363983504478373443788241 = (12101825017870724619729 : Int) * 4363983504478373443788241 := rfl
  have hBridge19 : (q11EdgeS002G034082P02LogP0 * (q11EdgeS002G034082P02LogY ^ 2)) = q11EdgeS002G034082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 0 q11EdgeS002G034082P02LogP0 q11EdgeS002G034082P02LogP1 q11EdgeS002G034082P02LogP0_exact hBridge19
theorem q11EdgeS002G034082P02LogP2_exact : (q11EdgeS002G034082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P02LogP2 := by
  have hBridge1 : q11EdgeS002G034082P02LogP2 = N3.frac (146454168763161764261666609284188211656033441) (19044352027359345651115951138074749371788849874081) := rfl
  have hBridge2 : q11EdgeS002G034082P02LogP1 = N3.frac (12101825017870724619729) (4363983504478373443788241) := rfl
  have hBridge3 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt4 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge8 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge10 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge9.trans hBridge8
  have hInt11 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19044352027359345651115951138074749371788849874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12101825017870724619729 : Int) * (12101825017870724619729 : Int) * (19044352027359345651115951138074749371788849874081 : Int) = (146454168763161764261666609284188211656033441 : Int) * 4363983504478373443788241 * 4363983504478373443788241 := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogP1 * (q11EdgeS002G034082P02LogY ^ 2)) = N3.frac (146454168763161764261666609284188211656033441) (19044352027359345651115951138074749371788849874081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19044352027359345651115951138074749371788849874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19044352027359345651115951138074749371788849874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146454168763161764261666609284188211656033441 : Int) * 19044352027359345651115951138074749371788849874081 = (146454168763161764261666609284188211656033441 : Int) * 19044352027359345651115951138074749371788849874081 := rfl
  have hBridge19 : (q11EdgeS002G034082P02LogP1 * (q11EdgeS002G034082P02LogY ^ 2)) = q11EdgeS002G034082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 1 q11EdgeS002G034082P02LogP1 q11EdgeS002G034082P02LogP2 q11EdgeS002G034082P02LogP1_exact hBridge19
theorem q11EdgeS002G034082P02LogP3_exact : (q11EdgeS002G034082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P02LogP3 := by
  have hBridge1 : q11EdgeS002G034082P02LogP3 = N3.frac (1772362723509492237163724323799405763176228096769057780263232357489) (83109238100875453365747609421577404890942778510993858862666459244478481521) := rfl
  have hBridge2 : q11EdgeS002G034082P02LogP2 = N3.frac (146454168763161764261666609284188211656033441) (19044352027359345651115951138074749371788849874081) := rfl
  have hBridge3 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt4 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge8 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge10 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge9.trans hBridge8
  have hInt11 : (19044352027359345651115951138074749371788849874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83109238100875453365747609421577404890942778510993858862666459244478481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146454168763161764261666609284188211656033441 : Int) * (12101825017870724619729 : Int) * (83109238100875453365747609421577404890942778510993858862666459244478481521 : Int) = (1772362723509492237163724323799405763176228096769057780263232357489 : Int) * 19044352027359345651115951138074749371788849874081 * 4363983504478373443788241 := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogP2 * (q11EdgeS002G034082P02LogY ^ 2)) = N3.frac (1772362723509492237163724323799405763176228096769057780263232357489) (83109238100875453365747609421577404890942778510993858862666459244478481521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83109238100875453365747609421577404890942778510993858862666459244478481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83109238100875453365747609421577404890942778510993858862666459244478481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1772362723509492237163724323799405763176228096769057780263232357489 : Int) * 83109238100875453365747609421577404890942778510993858862666459244478481521 = (1772362723509492237163724323799405763176228096769057780263232357489 : Int) * 83109238100875453365747609421577404890942778510993858862666459244478481521 := rfl
  have hBridge19 : (q11EdgeS002G034082P02LogP2 * (q11EdgeS002G034082P02LogY ^ 2)) = q11EdgeS002G034082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 2 q11EdgeS002G034082P02LogP2 q11EdgeS002G034082P02LogP3 q11EdgeS002G034082P02LogP2_exact hBridge19
theorem q11EdgeS002G034082P02LogP4_exact : (q11EdgeS002G034082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P02LogP4 := by
  have hBridge1 : q11EdgeS002G034082P02LogP4 = N3.frac (21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481) (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561) := rfl
  have hBridge2 : q11EdgeS002G034082P02LogP3 = N3.frac (1772362723509492237163724323799405763176228096769057780263232357489) (83109238100875453365747609421577404890942778510993858862666459244478481521) := rfl
  have hBridge3 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt4 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge8 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge10 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge9.trans hBridge8
  have hInt11 : (83109238100875453365747609421577404890942778510993858862666459244478481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1772362723509492237163724323799405763176228096769057780263232357489 : Int) * (12101825017870724619729 : Int) * (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 : Int) = (21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481 : Int) * 83109238100875453365747609421577404890942778510993858862666459244478481521 * 4363983504478373443788241 := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogP3 * (q11EdgeS002G034082P02LogY ^ 2)) = N3.frac (21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481) (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481 : Int) * 362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 = (21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481 : Int) * 362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 := rfl
  have hBridge19 : (q11EdgeS002G034082P02LogP3 * (q11EdgeS002G034082P02LogY ^ 2)) = q11EdgeS002G034082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 3 q11EdgeS002G034082P02LogP3 q11EdgeS002G034082P02LogP4 q11EdgeS002G034082P02LogP3_exact hBridge19
theorem q11EdgeS002G034082P02LogP5_exact : (q11EdgeS002G034082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P02LogP5 := by
  have hBridge1 : q11EdgeS002G034082P02LogP5 = N3.frac (259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649) (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201) := rfl
  have hBridge2 : q11EdgeS002G034082P02LogP4 = N3.frac (21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481) (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561) := rfl
  have hBridge3 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt4 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge8 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge10 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge9.trans hBridge8
  have hInt11 : (362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21448823548108667051124913543173318497893679808795872557479877438397599338307977710300481 : Int) * (12101825017870724619729 : Int) * (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 : Int) = (259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649 : Int) * 362687344141986018887576527033829567027692687496661814402912801889266525013780252029939609555594561 * 4363983504478373443788241 := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogP4 * (q11EdgeS002G034082P02LogY ^ 2)) = N3.frac (259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649) (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649 : Int) * 1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 = (259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649 : Int) * 1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 := rfl
  have hBridge19 : (q11EdgeS002G034082P02LogP4 * (q11EdgeS002G034082P02LogY ^ 2)) = q11EdgeS002G034082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 4 q11EdgeS002G034082P02LogP4 q11EdgeS002G034082P02LogP5 q11EdgeS002G034082P02LogP4_exact hBridge19
theorem q11EdgeS002G034082P02LogP6_exact : (q11EdgeS002G034082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P02LogP6 := by
  have hBridge1 : q11EdgeS002G034082P02LogP6 = N3.frac (3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121) (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441) := rfl
  have hBridge2 : q11EdgeS002G034082P02LogP5 = N3.frac (259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649) (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201) := rfl
  have hBridge3 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hInt4 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge8 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge10 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge9.trans hBridge8
  have hInt11 : (1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (259569909418396188681388436363996787511276185889291143001440022820090357042196407412147455467021571445050789649 : Int) * (12101825017870724619729 : Int) * (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 : Int) = (3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121 : Int) * 1582761587118698014059629162060178495133431036116768692128197751842783741334852114729103986769172544861638841833354935357201 * 4363983504478373443788241 := rfl
  have hBridge15 : (q11EdgeS002G034082P02LogP5 * (q11EdgeS002G034082P02LogY ^ 2)) = N3.frac (3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121) (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121 : Int) * 6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 = (3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121 : Int) * 6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 := rfl
  have hBridge19 : (q11EdgeS002G034082P02LogP5 * (q11EdgeS002G034082P02LogY ^ 2)) = q11EdgeS002G034082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02LogY ^ 2) 5 q11EdgeS002G034082P02LogP5 q11EdgeS002G034082P02LogP6 q11EdgeS002G034082P02LogP5_exact hBridge19
def q11EdgeS002G034082P02LogPositive : QI := ⟨((1408338175169 : Rat) / 1099511627776), ((1408338175171 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P02LogPositive_exact : logPos q11EdgeS002G034082P02LogArgument q11EdgeS002G034082P02LogK = q11EdgeS002G034082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P02LogArgument q11EdgeS002G034082P02LogK q11EdgeS002G034082P02LogDown q11EdgeS002G034082P02LogUp q11EdgeS002G034082P02LogY q11EdgeS002G034082P02LogH0 q11EdgeS002G034082P02LogP6 q11EdgeS002G034082P02LogPositive
    q11EdgeS002G034082P02LogDown_exact q11EdgeS002G034082P02LogUp_exact q11EdgeS002G034082P02LogY_exact q11EdgeS002G034082P02LogH0_exact q11EdgeS002G034082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P02LogDown = N3.frac (989503332553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P02LogUp = N3.frac (494751666277) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G034082P02LogY = N3.frac (-110008295223) (2089014960329) := rfl
  have hBridge7 : q11EdgeS002G034082P02LogH0 = N3.frac (609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612) (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385) := rfl
  have hBridge8 : q11EdgeS002G034082P02LogP6 = N3.frac (3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121) (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (989503332553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989503332552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2089014960329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089014960328 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-110008295223 : Int) * 1 < (0 : Int) * 2089014960329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110008295222 rfl
  have hBridge16 : q11EdgeS002G034082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082P02LogY) = N3.frac (110008295223) (2089014960329) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-110008295223) (2089014960329))
  have hInt18 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-110008295223 : Int) * (609927428064413856401025808445309029999374136682589938385612832369430069308796048606723397959943246984736134286953893242033612 : Int) * (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 : Int) = (-67097076571115134975415975415493802421638913533409107786173876479073473664775387265824285385479152642622057235394996485158858181785035476 : Int) * 2089014960329 * 609363211040698735412957227393168720626370948904955946469356134459471740413918064170705034906131429771730954105841650112522385 := rfl
  have hBridge22 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0) = N3.frac (-67097076571115134975415975415493802421638913533409107786173876479073473664775387265824285385479152642622057235394996485158858181785035476) (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-67097076571115134975415975415493802421638913533409107786173876479073473664775387265824285385479152642622057235394996485158858181785035476 : Int) * (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 : Int) = (-134194153142230269950831950830987604843277827066818215572347752958146947329550774531648570770958305285244114470789992970317716363570070952 : Int) * 1 * 1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) = N3.frac (-134194153142230269950831950830987604843277827066818215572347752958146947329550774531648570770958305285244114470789992970317716363570070952) (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14429130194320527160231731636376077611050107776823738446050412217900315092383802996945920901250792713269154046273953498428842456320469476843228698921597435122089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110008295223 : Int) * (3141269623685984826873302818430993721404374334223699520029297881372516996623138866164836610314567121929165806906604702869216694385121 : Int) * (14429130194320527160231731636376077611050107776823738446050412217900315092383802996945920901250792713269154046273953498428842456320469476843228698921597435122089 : Int) = (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983 : Int) * 2089014960329 * 6907145457708008134439495330442958458916146030778222096563816444919484675210412346114407548033620893727871040347879522200449006605736204813938473441 := rfl
  have hBridge32 : ((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) = N3.frac (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983) (14429130194320527160231731636376077611050107776823738446050412217900315092383802996945920901250792713269154046273953498428842456320469476843228698921597435122089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2089014960329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-110008295223 : Int) * (-110008295223 : Int) * (4363983504478373443788241 : Int) = (12101825017870724619729 : Int) * 2089014960329 * 2089014960329 := rfl
  have hBridge37 : (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) = N3.frac (12101825017870724619729) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082P02LogY ^ 2) = (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogY) := pow_two q11EdgeS002G034082P02LogY
  have hBridge39 : (q11EdgeS002G034082P02LogY ^ 2) = N3.frac (12101825017870724619729) (4363983504478373443788241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4363983504478373443788241 - (12101825017870724619729 : Int) * 1) * (4363983504478373443788241 : Int) = (4351881679460502719168512 : Int) * 1 * 4363983504478373443788241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2)) = N3.frac (4351881679460502719168512) (4363983504478373443788241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14429130194320527160231731636376077611050107776823738446050412217900315092383802996945920901250792713269154046273953498428842456320469476843228698921597435122089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4363983504478373443788241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14389116567185469005072689143999545197582909516591531005251266607314467995098272180148898734092239495566665433470284930729798261387261316045431297311951497986048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4351881679460502719168512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983 : Int) * 4363983504478373443788241 * (14389116567185469005072689143999545197582909516591531005251266607314467995098272180148898734092239495566665433470284930729798261387261316045431297311951497986048 : Int) = (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983 : Int) * 14429130194320527160231731636376077611050107776823738446050412217900315092383802996945920901250792713269154046273953498428842456320469476843228698921597435122089 * (4351881679460502719168512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))) = N3.frac (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983) (14389116567185469005072689143999545197582909516591531005251266607314467995098272180148898734092239495566665433470284930729798261387261316045431297311951497986048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14389116567185469005072689143999545197582909516591531005251266607314467995098272180148898734092239495566665433470284930729798261387261316045431297311951497986048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983 : Int) * (7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 : Int) = (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983 : Int) * 1 * 14389116567185469005072689143999545197582909516591531005251266607314467995098272180148898734092239495566665433470284930729798261387261316045431297311951497986048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2)))) = N3.frac (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983) (7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G034082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G034082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G034082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((494751666277 : Int) * 1099511627776 - (989503332553 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G034082P02LogUp - q11EdgeS002G034082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (989503332553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (989503332553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (989503332553 : Int) = (1 : Int) * 1099511627776 * (989503332553 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082P02LogUp - q11EdgeS002G034082P02LogDown) / q11EdgeS002G034082P02LogDown) = N3.frac (1) (989503332553) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-134194153142230269950831950830987604843277827066818215572347752958146947329550774531648570770958305285244114470789992970317716363570070952 : Int) * 7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 - (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983 : Int) * 1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665) * (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) = (-291998538275194615751181990833608628594709148359905784980455330940579442444437342211884848151591334141985229774376367102165888770162804983563269575383028374270167 : Int) * 1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 * 7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) = N3.frac (-291998538275194615751181990833608628594709148359905784980455330940579442444437342211884848151591334141985229774376367102165888770162804983563269575383028374270167) (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-291998538275194615751181990833608628594709148359905784980455330940579442444437342211884848151591334141985229774376367102165888770162804983563269575383028374270167 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240) * (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 : Int) = (338354593253384873025113208417535117761695391772521641753277666500681334506812836299649931631671598441549573900580350620969923158431831053419410050161411445727244872643061198041 : Int) * 2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) + ((q11EdgeS002G034082P02LogK : Rat) * L2.lo)) = N3.frac (338354593253384873025113208417535117761695391772521641753277666500681334506812836299649931631671598441549573900580350620969923158431831053419410050161411445727244872643061198041) (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-134194153142230269950831950830987604843277827066818215572347752958146947329550774531648570770958305285244114470789992970317716363570070952 : Int) * 7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 + (345565716137489932282176840467034722957511825922884809322626402943436282203103554461986831609043506846633109380298782541796985274678557426576983 : Int) * 1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665) * (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) = (-291998538275194349665580564966360771318541988743169107696349370319276264022107075765947551761854398412124890810876095194671665940100247799884608072893809909993257 : Int) * 1272968864138137323563139309815314187004901991857924632505174652842026147659077630863021854778392709003452588617076114376966848486899464665 * 7194558283592734502536344571999772598791454758295765502625633303657233997549136090074449367046119747783332716735142465364899130693630658022715648655975748993024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) = N3.frac (-291998538275194349665580564966360771318541988743169107696349370319276264022107075765947551761854398412124890810876095194671665940100247799884608072893809909993257) (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (989503332553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-291998538275194349665580564966360771318541988743169107696349370319276264022107075765947551761854398412124890810876095194671665940100247799884608072893809909993257 : Int) * 989503332553 + (1 : Int) * 2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240) * (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) = (-291998538272395061529747186646457716712846610191795855986031267496854481655528052017558377806228496781657584308417382301642861445563631848561768886883655620923177 : Int) * 2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 * 989503332553 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) + ((q11EdgeS002G034082P02LogUp - q11EdgeS002G034082P02LogDown) / q11EdgeS002G034082P02LogDown)) = N3.frac (-291998538272395061529747186646457716712846610191795855986031267496854481655528052017558377806228496781657584308417382301642861445563631848561768886883655620923177) (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-291998538272395061529747186646457716712846610191795855986031267496854481655528052017558377806228496781657584308417382301642861445563631848561768886883655620923177 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240) * (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 : Int) = (338354593253651859321478432689835582148522433731192234432825308598880482706459884090000134242018933508314879560693160470357682702469195329669531454726599697224940895579415008039 : Int) * 2769904939183202783476492660219912450534710081943869718510868821908035089056417394678663006312756102896583095943029849165486165317047803338745524732550663362314240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) + ((q11EdgeS002G034082P02LogUp - q11EdgeS002G034082P02LogDown) / q11EdgeS002G034082P02LogDown)) + ((q11EdgeS002G034082P02LogK : Rat) * L2.hi)) = N3.frac (338354593253651859321478432689835582148522433731192234432825308598880482706459884090000134242018933508314879560693160470357682702469195329669531454726599697224940895579415008039) (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1408338175169 : Int) * 264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 ≤ (338354593253384873025113208417535117761695391772521641753277666500681334506812836299649931631671598441549573900580350620969923158431831053419410050161411445727244872643061198041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231770786926891411009392400903929471782704017296459875333721735556789099834693919742716269080984997538571825570943651205368830858278626618096898997234454575522029289644612386816 rfl
  have hInt115 : (338354593253384873025113208417535117761695391772521641753277666500681334506812836299649931631671598441549573900580350620969923158431831053419410050161411445727244872643061198041 : Int) * 1099511627776 < ((1408338175169 : Int)+1) * 264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32387933011692228467049236156227584123087273172125112164644507987602063901307800178268285811817822943356341385293173704364575715689097546746233473139716048477970710355387613183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) + ((q11EdgeS002G034082P02LogK : Rat) * L2.lo))) = N3.frac (1408338175169) 1099511627776 := root129_rdn_cert (1408338175169 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1408338175171 : Int)-1) * 264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 < (338354593253651859321478432689835582148522433731192234432825308598880482706459884090000134242018933508314879560693160470357682702469195329669531454726599697224940895579415008039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261166604298721063369339429964691051629867400899972394568964967222983280739507457016134354190989042369465411904207719569837374628754025304343338434963308043913838166805015691263 rfl
  have hInt119 : (338354593253651859321478432689835582148522433731192234432825308598880482706459884090000134242018933508314879560693160470357682702469195329669531454726599697224940895579415008039 : Int) * 1099511627776 ≤ (1408338175171 : Int) * 264158719938583639476441637060157055905791290468584987498366243544391163736001719920984554892802820481928166956236824909733406573967724164843132470374170624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2992115639862576107102207095466004275923889568612592929401276321407882996494262904850200701813778112462755052029105339896031945213698860499794035410862580086161833194984308736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) + ((q11EdgeS002G034082P02LogUp - q11EdgeS002G034082P02LogDown) / q11EdgeS002G034082P02LogDown)) + ((q11EdgeS002G034082P02LogK : Rat) * L2.hi))) = N3.frac (1408338175171) 1099511627776 := root129_rup_cert (1408338175171 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082P02LogPositive.lo = N3.frac (1408338175169) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G034082P02LogPositive.hi = N3.frac (1408338175171) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1408338175169 : Int) * 1099511627776 = (1408338175169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) + ((q11EdgeS002G034082P02LogK : Rat) * L2.lo))) = q11EdgeS002G034082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1408338175171 : Int) * 1099511627776 = (1408338175171 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082P02LogY * q11EdgeS002G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P02LogY) * q11EdgeS002G034082P02LogP6) / ((1 : Rat) - (q11EdgeS002G034082P02LogY ^ 2))))) + ((q11EdgeS002G034082P02LogUp - q11EdgeS002G034082P02LogDown) / q11EdgeS002G034082P02LogDown)) + ((q11EdgeS002G034082P02LogK : Rat) * L2.hi))) = q11EdgeS002G034082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082P02LogValue : QI := ⟨((1408338175169 : Rat) / 1099511627776), ((1408338175171 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P02LogValue_exact : logI q11EdgeS002G034082P02LogArgument = q11EdgeS002G034082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P02LogArgument q11EdgeS002G034082P02LogK q11EdgeS002G034082P02LogPositive q11EdgeS002G034082P02LogValue q11EdgeS002G034082P02LogK_exact q11EdgeS002G034082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P02LogArgument = N3.frac (357013816005226924538682740228633858320921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (357013816005226924538682740228633858320921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357013816005226924538682740228633858320920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P02LogPositive.lo = N3.frac (1408338175169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082P02LogPositive.hi = N3.frac (1408338175171) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G034082P02LogValue.lo = N3.frac (1408338175169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082P02LogValue.hi = N3.frac (1408338175171) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1408338175169 : Int) * 1099511627776 = (1408338175169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082P02LogPositive.lo = q11EdgeS002G034082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1408338175171 : Int) * 1099511627776 = (1408338175171 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G034082P02LogPositive.hi = q11EdgeS002G034082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P02AtanMagnitude : Rat := ((594174839507128422661 : Rat) / 63008539912500000000)
def q11EdgeS002G034082P02AtanReduced : Rat := ((63008539912500000000 : Rat) / 594174839507128422661)
def q11EdgeS002G034082P02AtanRatio : Rat := ((63008539912500000000 : Rat) / 594174839507128422661)
def q11EdgeS002G034082P02AtanDown : Rat := ((7287272373 : Rat) / 68719476736)
def q11EdgeS002G034082P02AtanUp : Rat := ((116596357969 : Rat) / 1099511627776)
def q11EdgeS002G034082P02AtanIndex : Nat := 0
theorem q11EdgeS002G034082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P02AtanArgument = q11EdgeS002G034082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P02AtanArgument = N3.frac (594174839507128422661) (63008539912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (0 : Int) * 63008539912500000000 ≤ (594174839507128422661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594174839507128422661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P02AtanMagnitude = N3.frac (594174839507128422661) (63008539912500000000) := rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594174839507128422661 : Int) * 63008539912500000000 = (594174839507128422661 : Int) * 63008539912500000000 := rfl
  have hBridge11 : q11EdgeS002G034082P02AtanArgument = q11EdgeS002G034082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P02AtanMagnitude = q11EdgeS002G034082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P02AtanMagnitude = N3.frac (594174839507128422661) (63008539912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (1 : Int) * 63008539912500000000 < (594174839507128422661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531166299594628422660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63008539912500000000 * (594174839507128422661 : Int) = (63008539912500000000 : Int) * 1 * (594174839507128422661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P02AtanMagnitude) = N3.frac (63008539912500000000) (594174839507128422661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P02AtanReduced = N3.frac (63008539912500000000) (594174839507128422661) := rfl
  have hInt14 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63008539912500000000 : Int) * 594174839507128422661 = (63008539912500000000 : Int) * 594174839507128422661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P02AtanMagnitude) = q11EdgeS002G034082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P02AtanIndex_exact : atIdx q11EdgeS002G034082P02AtanReduced = q11EdgeS002G034082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P02AtanReduced = N3.frac (63008539912500000000) (594174839507128422661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (594174839507128422661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594174839507128422660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63008539912500000000 : Int) * 8 < (1 : Int) * 594174839507128422661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90106520207128422660 rfl
  have hBridge13 : q11EdgeS002G034082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082P02AtanIndex]
theorem q11EdgeS002G034082P02AtanRatio_exact : (q11EdgeS002G034082P02AtanReduced - (q11EdgeS002G034082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P02AtanReduced * ((q11EdgeS002G034082P02AtanIndex : Rat) / 4)) = q11EdgeS002G034082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P02AtanReduced = N3.frac (63008539912500000000) (594174839507128422661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63008539912500000000 : Int) * 1 - (0 : Int) * 594174839507128422661) * (594174839507128422661 : Int) = (63008539912500000000 : Int) * 594174839507128422661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082P02AtanReduced - ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (63008539912500000000) (594174839507128422661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63008539912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 594174839507128422661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082P02AtanReduced * ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P02AtanReduced * ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63008539912500000000 : Int) * 1 * (594174839507128422661 : Int) = (63008539912500000000 : Int) * 594174839507128422661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P02AtanReduced - ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P02AtanReduced * ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63008539912500000000) (594174839507128422661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P02AtanRatio = N3.frac (63008539912500000000) (594174839507128422661) := rfl
  have hInt35 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (594174839507128422661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63008539912500000000 : Int) * 594174839507128422661 = (63008539912500000000 : Int) * 594174839507128422661 := rfl
  have hBridge38 : ((q11EdgeS002G034082P02AtanReduced - ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P02AtanReduced * ((q11EdgeS002G034082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P02AtanDown_exact : rdn q11EdgeS002G034082P02AtanRatio = q11EdgeS002G034082P02AtanDown := by
  have hBridge1 : q11EdgeS002G034082P02AtanRatio = N3.frac (63008539912500000000) (594174839507128422661) := rfl
  have hInt2 : 0 < (594174839507128422661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116596357968 : Int) * 594174839507128422661 ≤ (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229845353270840887152 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 < ((116596357968 : Int)+1) * 594174839507128422661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364329486236287535508 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P02AtanRatio) = N3.frac (116596357968) 1099511627776 := root129_rdn_cert (116596357968 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116596357968 : Int) * 68719476736 = (7287272373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P02AtanRatio) = q11EdgeS002G034082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P02AtanUp_exact : rup q11EdgeS002G034082P02AtanRatio = q11EdgeS002G034082P02AtanUp := by
  have hBridge1 : q11EdgeS002G034082P02AtanRatio = N3.frac (63008539912500000000) (594174839507128422661) := rfl
  have hInt2 : 0 < (594174839507128422661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116596357969 : Int)-1) * 594174839507128422661 < (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229845353270840887151 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 ≤ (116596357969 : Int) * 594174839507128422661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364329486236287535509 rfl
  have hBridge5 : (rup q11EdgeS002G034082P02AtanRatio) = N3.frac (116596357969) 1099511627776 := root129_rup_cert (116596357969 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P02AtanUp = N3.frac (116596357969) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116596357969 : Int) * 1099511627776 = (116596357969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P02AtanRatio) = q11EdgeS002G034082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P02AtanH0 : Rat := ((900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637 : Rat) / (385 * 2 ^ 360))
def q11EdgeS002G034082P02AtanH1 : Rat := ((190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS002G034082P02AtanH2 : Rat := ((8044476258188057352119771335540353848990620582401290333531584872677 : Rat) / (385 * 2 ^ 216))
def q11EdgeS002G034082P02AtanH3 : Rat := ((243182391294446546596059307743263978223469911 : Rat) / (77 * 2 ^ 144))
def q11EdgeS002G034082P02AtanH4 : Rat := ((51468092263821495890495 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G034082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P02AtanP1 : Rat := ((53104338638289051129 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G034082P02AtanP2 : Rat := ((2820070782210079433120307995159176174641 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G034082P02AtanP3 : Rat := ((149757993802428748916757645345114861310065578486947882219689 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G034082P02AtanP4 : Rat := ((7952799216674969266527540704198930298422513843254600874976994164163342131478881 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G034082P02AtanP5 : Rat := ((422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G034082P02AtanP6 : Rat := ((22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G034082P02AtanH6_exact : hsum (-q11EdgeS002G034082P02AtanDown ^ 2) 6 0 = q11EdgeS002G034082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge8 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (-53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P02AtanH5_exact : hsum (-q11EdgeS002G034082P02AtanDown ^ 2) 5 1 = q11EdgeS002G034082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge8 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (-53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-53104338638289051129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH6)) = q11EdgeS002G034082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P02AtanDown ^ 2) 5 0 q11EdgeS002G034082P02AtanH6 q11EdgeS002G034082P02AtanH5 q11EdgeS002G034082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2d2577a4c21da797 : q11EdgeS002G034082P02AtanH4 = N3.frac (51468092263821495890495) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanH4_exact : hsum (-q11EdgeS002G034082P02AtanDown ^ 2) 4 2 = q11EdgeS002G034082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge8 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (-53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P02AtanH4 = N3.frac (51468092263821495890495) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2d2577a4c21da797
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53104338638289051129 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-53104338638289051129 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH5) = N3.frac (-53104338638289051129) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-53104338638289051129 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51468092263821495890495 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH5)) = N3.frac (51468092263821495890495) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51468092263821495890495 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51468092263821495890495 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH5)) = q11EdgeS002G034082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P02AtanDown ^ 2) 4 1 q11EdgeS002G034082P02AtanH5 q11EdgeS002G034082P02AtanH4 q11EdgeS002G034082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62a752fb69972944 : q11EdgeS002G034082P02AtanH3 = N3.frac (243182391294446546596059307743263978223469911) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanH3_exact : hsum (-q11EdgeS002G034082P02AtanDown ^ 2) 3 3 = q11EdgeS002G034082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge8 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (-53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P02AtanH3 = N3.frac (243182391294446546596059307743263978223469911) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_62a752fb69972944
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P02AtanH4 = N3.frac (51468092263821495890495) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2d2577a4c21da797
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53104338638289051129 : Int) * (51468092263821495890495 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-303686555627186851547656179409714048902095 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH4) = N3.frac (-303686555627186851547656179409714048902095) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-303686555627186851547656179409714048902095 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (243182391294446546596059307743263978223469911 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH4)) = N3.frac (243182391294446546596059307743263978223469911) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (243182391294446546596059307743263978223469911 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (243182391294446546596059307743263978223469911 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH4)) = q11EdgeS002G034082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P02AtanDown ^ 2) 3 2 q11EdgeS002G034082P02AtanH4 q11EdgeS002G034082P02AtanH3 q11EdgeS002G034082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00ed0255780c41d6 : q11EdgeS002G034082P02AtanH2 = N3.frac (8044476258188057352119771335540353848990620582401290333531584872677) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanH2_exact : hsum (-q11EdgeS002G034082P02AtanDown ^ 2) 2 4 = q11EdgeS002G034082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge8 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (-53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P02AtanH2 = N3.frac (8044476258188057352119771335540353848990620582401290333531584872677) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_00ed0255780c41d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P02AtanH3 = N3.frac (243182391294446546596059307743263978223469911) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_62a752fb69972944
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-53104338638289051129 : Int) * (243182391294446546596059307743263978223469911 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-12914040058169204723983359220453887912860352688198246610072079519 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH3) = N3.frac (-12914040058169204723983359220453887912860352688198246610072079519) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-12914040058169204723983359220453887912860352688198246610072079519 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8044476258188057352119771335540353848990620582401290333531584872677 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH3)) = N3.frac (8044476258188057352119771335540353848990620582401290333531584872677) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8044476258188057352119771335540353848990620582401290333531584872677 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8044476258188057352119771335540353848990620582401290333531584872677 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH3)) = q11EdgeS002G034082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P02AtanDown ^ 2) 2 3 q11EdgeS002G034082P02AtanH3 q11EdgeS002G034082P02AtanH2 q11EdgeS002G034082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5b4f1ee892dda8b7 : q11EdgeS002G034082P02AtanH1 = N3.frac (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanH1_exact : hsum (-q11EdgeS002G034082P02AtanDown ^ 2) 1 5 = q11EdgeS002G034082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge8 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (-53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P02AtanH1 = N3.frac (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5b4f1ee892dda8b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P02AtanH2 = N3.frac (8044476258188057352119771335540353848990620582401290333531584872677) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_00ed0255780c41d6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-53104338638289051129 : Int) * (8044476258188057352119771335540353848990620582401290333531584872677 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-427196591382494982858976897609607445958904406998721139469770980049441612758532608102333 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH2) = N3.frac (-427196591382494982858976897609607445958904406998721139469770980049441612758532608102333) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-427196591382494982858976897609607445958904406998721139469770980049441612758532608102333 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH2)) = N3.frac (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH2)) = q11EdgeS002G034082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P02AtanDown ^ 2) 1 4 q11EdgeS002G034082P02AtanH2 q11EdgeS002G034082P02AtanH1 q11EdgeS002G034082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7e75e2da107e5566 : q11EdgeS002G034082P02AtanH0 = N3.frac (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanH0_exact : hsum (-q11EdgeS002G034082P02AtanDown ^ 2) 0 6 = q11EdgeS002G034082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge8 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (-53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P02AtanH0 = N3.frac (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7e75e2da107e5566
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P02AtanH1 = N3.frac (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5b4f1ee892dda8b7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-53104338638289051129 : Int) * (190187856243620372281245234843697201100798904835982707796169318163718081511549751755919561 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-3366600107617150963769394565039609135949017409753962509521594170821536389681135947909938323572338733180078123 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH1) = N3.frac (-3366600107617150963769394565039609135949017409753962509521594170821536389681135947909938323572338733180078123) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-3366600107617150963769394565039609135949017409753962509521594170821536389681135947909938323572338733180078123 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH1)) = N3.frac (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P02AtanDown ^ 2)) * q11EdgeS002G034082P02AtanH1)) = q11EdgeS002G034082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P02AtanDown ^ 2) 0 5 q11EdgeS002G034082P02AtanH1 q11EdgeS002G034082P02AtanH0 q11EdgeS002G034082P02AtanH1_exact hBridge33
theorem q11EdgeS002G034082P02AtanP0_exact : (q11EdgeS002G034082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d5d6cae0304bb91f : q11EdgeS002G034082P02AtanP1 = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanP1_exact : (q11EdgeS002G034082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P02AtanP1 = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d5d6cae0304bb91f
  have hBridge2 : q11EdgeS002G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge10 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (53104338638289051129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02AtanP0 * (q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53104338638289051129 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (53104338638289051129 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P02AtanP0 * (q11EdgeS002G034082P02AtanDown ^ 2)) = q11EdgeS002G034082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02AtanDown ^ 2) 0 q11EdgeS002G034082P02AtanP0 q11EdgeS002G034082P02AtanP1 q11EdgeS002G034082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c630d7ccef587dd : q11EdgeS002G034082P02AtanP2 = N3.frac (2820070782210079433120307995159176174641) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanP2_exact : (q11EdgeS002G034082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P02AtanP2 = N3.frac (2820070782210079433120307995159176174641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c630d7ccef587dd
  have hBridge2 : q11EdgeS002G034082P02AtanP1 = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d5d6cae0304bb91f
  have hBridge3 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge10 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53104338638289051129 : Int) * (53104338638289051129 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2820070782210079433120307995159176174641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02AtanP1 * (q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (2820070782210079433120307995159176174641) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2820070782210079433120307995159176174641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2820070782210079433120307995159176174641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P02AtanP1 * (q11EdgeS002G034082P02AtanDown ^ 2)) = q11EdgeS002G034082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02AtanDown ^ 2) 1 q11EdgeS002G034082P02AtanP1 q11EdgeS002G034082P02AtanP2 q11EdgeS002G034082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8681807e6abd112f : q11EdgeS002G034082P02AtanP3 = N3.frac (149757993802428748916757645345114861310065578486947882219689) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanP3_exact : (q11EdgeS002G034082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P02AtanP3 = N3.frac (149757993802428748916757645345114861310065578486947882219689) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8681807e6abd112f
  have hBridge2 : q11EdgeS002G034082P02AtanP2 = N3.frac (2820070782210079433120307995159176174641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c630d7ccef587dd
  have hBridge3 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge10 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2820070782210079433120307995159176174641 : Int) * (53104338638289051129 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (149757993802428748916757645345114861310065578486947882219689 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02AtanP2 * (q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (149757993802428748916757645345114861310065578486947882219689) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149757993802428748916757645345114861310065578486947882219689 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (149757993802428748916757645345114861310065578486947882219689 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P02AtanP2 * (q11EdgeS002G034082P02AtanDown ^ 2)) = q11EdgeS002G034082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02AtanDown ^ 2) 2 q11EdgeS002G034082P02AtanP2 q11EdgeS002G034082P02AtanP3 q11EdgeS002G034082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_82cf4ece3ba16d27 : q11EdgeS002G034082P02AtanP4 = N3.frac (7952799216674969266527540704198930298422513843254600874976994164163342131478881) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanP4_exact : (q11EdgeS002G034082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P02AtanP4 = N3.frac (7952799216674969266527540704198930298422513843254600874976994164163342131478881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_82cf4ece3ba16d27
  have hBridge2 : q11EdgeS002G034082P02AtanP3 = N3.frac (149757993802428748916757645345114861310065578486947882219689) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8681807e6abd112f
  have hBridge3 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge10 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149757993802428748916757645345114861310065578486947882219689 : Int) * (53104338638289051129 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (7952799216674969266527540704198930298422513843254600874976994164163342131478881 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02AtanP3 * (q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (7952799216674969266527540704198930298422513843254600874976994164163342131478881) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7952799216674969266527540704198930298422513843254600874976994164163342131478881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (7952799216674969266527540704198930298422513843254600874976994164163342131478881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P02AtanP3 * (q11EdgeS002G034082P02AtanDown ^ 2)) = q11EdgeS002G034082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02AtanDown ^ 2) 3 q11EdgeS002G034082P02AtanP3 q11EdgeS002G034082P02AtanP4 q11EdgeS002G034082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b206bbbc98df8c79 : q11EdgeS002G034082P02AtanP5 = N3.frac (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanP5_exact : (q11EdgeS002G034082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P02AtanP5 = N3.frac (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b206bbbc98df8c79
  have hBridge2 : q11EdgeS002G034082P02AtanP4 = N3.frac (7952799216674969266527540704198930298422513843254600874976994164163342131478881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_82cf4ece3ba16d27
  have hBridge3 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge10 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7952799216674969266527540704198930298422513843254600874976994164163342131478881 : Int) * (53104338638289051129 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02AtanP4 * (q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P02AtanP4 * (q11EdgeS002G034082P02AtanDown ^ 2)) = q11EdgeS002G034082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02AtanDown ^ 2) 4 q11EdgeS002G034082P02AtanP4 q11EdgeS002G034082P02AtanP5 q11EdgeS002G034082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_99558f823b4ccb09 : q11EdgeS002G034082P02AtanP6 = N3.frac (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanP6_exact : (q11EdgeS002G034082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P02AtanP6 = N3.frac (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_99558f823b4ccb09
  have hBridge2 : q11EdgeS002G034082P02AtanP5 = N3.frac (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b206bbbc98df8c79
  have hBridge3 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7287272373 : Int) * (7287272373 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53104338638289051129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P02AtanDown ^ 2) = (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanDown) := pow_two q11EdgeS002G034082P02AtanDown
  have hBridge10 : (q11EdgeS002G034082P02AtanDown ^ 2) = N3.frac (53104338638289051129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (422328142724627469900211215401639070634929728178786511461720269970436372508085041752821314992706649 : Int) * (53104338638289051129 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P02AtanP5 * (q11EdgeS002G034082P02AtanDown ^ 2)) = N3.frac (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P02AtanP5 * (q11EdgeS002G034082P02AtanDown ^ 2)) = q11EdgeS002G034082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P02AtanDown ^ 2) 5 q11EdgeS002G034082P02AtanP5 q11EdgeS002G034082P02AtanP6 q11EdgeS002G034082P02AtanP5_exact hBridge19
def q11EdgeS002G034082P02AtanSeries : QI := ⟨((403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Rat) / (5005 * 2 ^ 468)), ((403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS002G034082P02AtanShifted : QI := ⟨((403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Rat) / (5005 * 2 ^ 468)), ((403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS002G034082P02AtanPositive : QI := ⟨((106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863 : Rat) / (95462799072265625 * 2 ^ 468)), ((106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS002G034082P02AtanValue : QI := ⟨((1610946595761 : Rat) / 1099511627776), ((1610946595763 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7c88370533b39612 : q11EdgeS002G034082P02AtanSeries.lo = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01dba4264622e7bc : q11EdgeS002G034082P02AtanSeries.hi = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanSeries_exact : atser q11EdgeS002G034082P02AtanRatio = q11EdgeS002G034082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P02AtanRatio q11EdgeS002G034082P02AtanDown q11EdgeS002G034082P02AtanUp q11EdgeS002G034082P02AtanH0 q11EdgeS002G034082P02AtanP6 q11EdgeS002G034082P02AtanSeries
    q11EdgeS002G034082P02AtanDown_exact q11EdgeS002G034082P02AtanUp_exact q11EdgeS002G034082P02AtanH0_exact q11EdgeS002G034082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P02AtanDown = N3.frac (7287272373) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G034082P02AtanUp = N3.frac (116596357969) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P02AtanH0 = N3.frac (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7e75e2da107e5566
  have hBridge7 : q11EdgeS002G034082P02AtanP6 = N3.frac (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_99558f823b4ccb09
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (7287272373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7287272373 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7287272373 : Int) * (900822294260308641773680635198855146403688763919949187712785429869078938279443114785614176054563611934114887637 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (6564537417945623635650496611409708469616471434604364899183172321961867953879957964202274002999579549818568516885109352601 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanH0) = N3.frac (6564537417945623635650496611409708469616471434604364899183172321961867953879957964202274002999579549818568516885109352601) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7287272373 : Int) * (22427456707728287570440995156693271956399215918357107097335602945526817058618800880240318746223825528724110545659256721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (163434985662881885602673955431997686762843666720705570098615961254234997881897909192963356400070881849843328718380656574657868933 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanP6) = N3.frac (163434985662881885602673955431997686762843666720705570098615961254234997881897909192963356400070881849843328718380656574657868933) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (163434985662881885602673955431997686762843666720705570098615961254234997881897909192963356400070881849843328718380656574657868933 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (163434985662881885602673955431997686762843666720705570098615961254234997881897909192963356400070881849843328718380656574657868933 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanP6) / (13 : Rat)) = N3.frac (163434985662881885602673955431997686762843666720705570098615961254234997881897909192963356400070881849843328718380656574657868933) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6564537417945623635650496611409708469616471434604364899183172321961867953879957964202274002999579549818568516885109352601 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (163434985662881885602673955431997686762843666720705570098615961254234997881897909192963356400070881849843328718380656574657868933 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanH0) - ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanP6) / (13 : Rat))) = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6564537417945623635650496611409708469616471434604364899183172321961867953879957964202274002999579549818568516885109352601 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (163434985662881885602673955431997686762843666720705570098615961254234997881897909192963356400070881849843328718380656574657868933 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (403001969214713662185438949677974687479622697702215901822890363441643505409883515135814114863759043947840461312976744999356234702546566439042053 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanH0) + ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanP6) / (13 : Rat))) = N3.frac (403001969214713662185438949677974687479622697702215901822890363441643505409883515135814114863759043947840461312976744999356234702546566439042053) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((116596357969 : Int) * 68719476736 - (7287272373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G034082P02AtanUp - q11EdgeS002G034082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((403001969214713662185438949677974687479622697702215901822890363441643505409883515135814114863759043947840461312976744999356234702546566439042053 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanH0) + ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P02AtanUp - q11EdgeS002G034082P02AtanDown)) = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082P02AtanSeries.lo = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7c88370533b39612
  have hBridge52 : q11EdgeS002G034082P02AtanSeries.hi = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_01dba4264622e7bc
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanH0) - ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanP6) / (13 : Rat))) = q11EdgeS002G034082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanH0) + ((q11EdgeS002G034082P02AtanDown * q11EdgeS002G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P02AtanUp - q11EdgeS002G034082P02AtanDown)) = q11EdgeS002G034082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff67fd8603f5c29d : q11EdgeS002G034082P02AtanShifted.lo = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_850ee75fa13eb7cb : q11EdgeS002G034082P02AtanShifted.hi = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanShifted_exact : atanS q11EdgeS002G034082P02AtanReduced = q11EdgeS002G034082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P02AtanReduced q11EdgeS002G034082P02AtanRatio q11EdgeS002G034082P02AtanIndex q11EdgeS002G034082P02AtanSeries q11EdgeS002G034082P02AtanShifted
    q11EdgeS002G034082P02AtanIndex_exact q11EdgeS002G034082P02AtanRatio_exact q11EdgeS002G034082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P02AtanSeries.lo = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7c88370533b39612
  have hBridge5 : q11EdgeS002G034082P02AtanSeries.hi = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_01dba4264622e7bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082P02AtanSeries.lo) = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082P02AtanSeries.hi) = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082P02AtanShifted.lo = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ff67fd8603f5c29d
  have hBridge17 : q11EdgeS002G034082P02AtanShifted.hi = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_850ee75fa13eb7cb
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082P02AtanSeries.lo) = q11EdgeS002G034082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082P02AtanSeries.hi) = q11EdgeS002G034082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_95a46013621cd08e : q11EdgeS002G034082P02AtanPositive.lo = N3.frac (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a19b348f293d7d8 : q11EdgeS002G034082P02AtanPositive.hi = N3.frac (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P02AtanPositive_exact : atanP q11EdgeS002G034082P02AtanMagnitude = q11EdgeS002G034082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P02AtanMagnitude q11EdgeS002G034082P02AtanReduced q11EdgeS002G034082P02AtanShifted q11EdgeS002G034082P02AtanPositive
    q11EdgeS002G034082P02AtanReduced_exact q11EdgeS002G034082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P02AtanMagnitude = N3.frac (594174839507128422661) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (1 : Int) * 63008539912500000000 < (594174839507128422661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531166299594628422660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P02AtanShifted.lo = N3.frac (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ff67fd8603f5c29d
  have hBridge24 : q11EdgeS002G034082P02AtanShifted.hi = N3.frac (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_850ee75fa13eb7cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (403001969218182965140207619271022178227531731186140743713454353931325567985127560047205903924587811923478265960071105752071690921797570354019333 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P02AtanShifted.hi) = N3.frac (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (403001969214587817246478530626060628533940059483408512199515420152667571119717754187445053473680462163412406733952365636243081596984079879963643 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P02AtanShifted.lo) = N3.frac (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P02AtanPositive.lo = N3.frac (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95a46013621cd08e
  have hBridge46 : q11EdgeS002G034082P02AtanPositive.hi = N3.frac (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a19b348f293d7d8
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P02AtanShifted.hi) = q11EdgeS002G034082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P02AtanShifted.lo) = q11EdgeS002G034082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P02AtanValue_exact : atanI q11EdgeS002G034082P02AtanArgument = q11EdgeS002G034082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P02AtanArgument q11EdgeS002G034082P02AtanMagnitude q11EdgeS002G034082P02AtanPositive q11EdgeS002G034082P02AtanValue
    q11EdgeS002G034082P02AtanMagnitude_exact q11EdgeS002G034082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P02AtanArgument = N3.frac (594174839507128422661) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (0 : Int) * 63008539912500000000 ≤ (594174839507128422661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594174839507128422661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P02AtanPositive.lo = N3.frac (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95a46013621cd08e
  have hBridge10 : q11EdgeS002G034082P02AtanPositive.hi = N3.frac (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a19b348f293d7d8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1610946595761 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60262317571864599659245882687986004323560431893753685980487006809153490275446214326351812729373929663639685875200312308517719647545156031496424389566621810688 rfl
  have hInt13 : (106599078839321906536190389059431306400708737516038317304158543179411180921919945874484758280998238153261427778196054943306110326649919602699555693973794790863 : Int) * 1099511627776 < ((1610946595761 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12494238730125650084741430481603249565239068311046851853690162128828502464704917798599911447073803248992642537586932102629093975479171034103575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P02AtanPositive.lo) = N3.frac (1610946595761) 1099511627776 := root129_rdn_cert (1610946595761 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1610946595763 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62901477626155205269730060771009655240982791951110159487489015911332612242266582801111521567917145202060137457081369955607105549337171142532273809290969481215 rfl
  have hInt17 : (106599078839390478540752801003633547949675707615034690230591427204228556659213424756966127336856497891035880064127250290376378927576417822627750890323779707441 : Int) * 1099511627776 ≤ (1610946595763 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9855078675835044474257252398579598647816708253690378346688153026649380497884549323840202608530587710572190955705874455539708073687155923067726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS002G034082P02AtanPositive.hi) = N3.frac (1610946595763) 1099511627776 := root129_rup_cert (1610946595763 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P02AtanValue.lo = N3.frac (1610946595761) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082P02AtanValue.hi = N3.frac (1610946595763) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610946595761 : Int) * 1099511627776 = (1610946595761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P02AtanPositive.lo) = q11EdgeS002G034082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610946595763 : Int) * 1099511627776 = (1610946595763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P02AtanPositive.hi) = q11EdgeS002G034082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P02 : EV := ⟨⟨((-423593627867 : Rat) / 1099511627776), ((-52949203483 : Rat) / 137438953472)⟩, ⟨((1408338175169 : Rat) / 2199023255552), ((1408338175171 : Rat) / 2199023255552)⟩, ⟨((1610946595761 : Rat) / 1099511627776), ((1610946595763 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082P02AtU_exact : edge q11EdgeS002G034082P02U q11EdgeS002G034082Y = q11EdgeS002G034082P02 := by
  refine q11Edge082_exact q11EdgeS002G034082P02U q11EdgeS002G034082Y q11EdgeS002G034082P02LogArgument q11EdgeS002G034082P02AtanArgument q11EdgeS002G034082P02LogValue q11EdgeS002G034082P02AtanValue q11EdgeS002G034082P02
    q11EdgeS002G034082P02LogArgument_exact q11EdgeS002G034082P02AtanArgument_exact q11EdgeS002G034082P02LogValue_exact q11EdgeS002G034082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P02U = N3.frac (594174839507128422661) (314922578426440445000) := rfl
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
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (594174839507128422661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594174839507128422661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P02LogValue.lo = N3.frac (1408338175169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082P02LogValue.hi = N3.frac (1408338175171) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1408338175169 : Int) * (2199023255552 : Int) = (1408338175169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.lo) = N3.frac (1408338175169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1408338175171 : Int) * (2199023255552 : Int) = (1408338175171 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.hi) = N3.frac (1408338175171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P02AtanValue.lo = N3.frac (1610946595761) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082P02AtanValue.hi = N3.frac (1610946595763) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1408338175169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-790685080383 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.lo) - (1 : Rat)) = N3.frac (-790685080383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (594174839507128422661 : Int) * (-790685080383 : Int) * (692522073658141108718943600640000 : Int) = (-469805180737249960973216783759163 : Int) * 314922578426440445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.lo) - (1 : Rat))) = N3.frac (-469805180737249960973216783759163) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1610946595761 : Int) * (2164131480181690964746698752 : Int) = (634396205474456073818203125 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.lo) = N3.frac (634396205474456073818203125) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-469805180737249960973216783759163 : Int) * 2164131480181690964746698752 + (634396205474456073818203125 : Int) * 692522073658141108718943600640000) * (692522073658141108718943600640000 : Int) = (-266798394985424017351391783759163 : Int) * 692522073658141108718943600640000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.lo)) = N3.frac (-266798394985424017351391783759163) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1408338175171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-790685080381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.hi) - (1 : Rat)) = N3.frac (-790685080381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (594174839507128422661 : Int) * (-790685080381 : Int) * (692522073658141108718943600640000 : Int) = (-469805180736061611294202526913841 : Int) * 314922578426440445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.hi) - (1 : Rat))) = N3.frac (-469805180736061611294202526913841) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1610946595763 : Int) * (2164131480181690964746698752 : Int) = (634396205475243680567109375 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.hi) = N3.frac (634396205475243680567109375) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-469805180736061611294202526913841 : Int) * 2164131480181690964746698752 + (634396205475243680567109375 : Int) * 692522073658141108718943600640000) * (692522073658141108718943600640000 : Int) = (-266798394983983633512727526913841 : Int) * 692522073658141108718943600640000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.hi)) = N3.frac (-266798394983983633512727526913841) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692522073658141108718943600640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-423593627867 : Int) * 692522073658141108718943600640000 ≤ (-266798394985424017351391783759163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382031070072936322711712549568512 rfl
  have hInt80 : (-266798394985424017351391783759163 : Int) * 1099511627776 < ((-423593627867 : Int)+1) * 692522073658141108718943600640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310491003585204786007231051071487 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.lo))) = N3.frac (-423593627867) 1099511627776 := root129_rdn_cert (-423593627867 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692522073658141108718943600640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-423593627864 : Int)-1) * 692522073658141108718943600640000 < (-266798394983983633512727526913841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580705701828634514823168219152383 rfl
  have hInt84 : (-266798394983983633512727526913841 : Int) * 1099511627776 ≤ (-423593627864 : Int) * 692522073658141108718943600640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111816371829506593895775381487616 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.hi))) = N3.frac (-423593627864) 1099511627776 := root129_rup_cert (-423593627864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P02.g.lo = N3.frac (-423593627867) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-423593627867 : Int) * 1099511627776 = (-423593627867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.lo))) = q11EdgeS002G034082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P02.g.hi = N3.frac (-52949203483) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-423593627864 : Int) * 137438953472 = (-52949203483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P02AtanValue.hi))) = q11EdgeS002G034082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P02.l.lo = N3.frac (1408338175169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1408338175169 : Int) * 2199023255552 = (1408338175169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.lo) = q11EdgeS002G034082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P02.l.hi = N3.frac (1408338175171) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1408338175171 : Int) * 2199023255552 = (1408338175171 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P02LogValue.hi) = q11EdgeS002G034082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P02.a.lo = N3.frac (1610946595761) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1610946595761 : Int) * 1099511627776 = (1610946595761 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082P02AtanValue.lo = q11EdgeS002G034082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P02.a.hi = N3.frac (1610946595763) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1610946595763 : Int) * 1099511627776 = (1610946595763 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082P02AtanValue.hi = q11EdgeS002G034082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P02_exact : edge (q11EdgeS002G034082X - pinnedEdge 2) q11EdgeS002G034082Y = q11EdgeS002G034082P02 := by
  rw [q11EdgeS002G034082P02U_exact]
  exact q11EdgeS002G034082P02AtU_exact

end Li2Lean.P0.Q11Data
end
