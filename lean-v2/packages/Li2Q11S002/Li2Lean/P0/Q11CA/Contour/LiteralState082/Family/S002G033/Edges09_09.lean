/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082F00U : Rat := ((55485998888959401 : Rat) / 19218764272370000)
def q11EdgeS002G033082F00LogArgument : Rat := ((3093227247697501551021713602841301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082F00AtanArgument : Rat := ((2642190423283781 : Rat) / 181522753906250)
theorem q11EdgeS002G033082F00U_exact : q11EdgeS002G033082X + frequencyEdge 0 = q11EdgeS002G033082F00U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 2 + (1 : Int) * 19218764272370000) * (19218764272370000 : Int) = (55485998888959401 : Int) * 19218764272370000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G033082X + frequencyEdge 0) = N3.frac (55485998888959401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082F00U = N3.frac (55485998888959401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55485998888959401 : Int) * 19218764272370000 = (55485998888959401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X + frequencyEdge 0) = q11EdgeS002G033082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082F00LogArgument_exact : q11EdgeS002G033082F00U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082F00LogArgument := by
  have hBridge1 : q11EdgeS002G033082F00U = N3.frac (55485998888959401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55485998888959401 : Int) * (55485998888959401 : Int) * (369360900156925575545416900000000 : Int) = (3078696072705603882183212626278801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082F00U * q11EdgeS002G033082F00U) = N3.frac (3078696072705603882183212626278801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00U ^ 2) = (q11EdgeS002G033082F00U * q11EdgeS002G033082F00U) := pow_two q11EdgeS002G033082F00U
  have hBridge8 : (q11EdgeS002G033082F00U ^ 2) = N3.frac (3078696072705603882183212626278801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3078696072705603882183212626278801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (3093227247697501551021713602841301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082F00U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (3093227247697501551021713602841301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082F00LogArgument = N3.frac (3093227247697501551021713602841301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3093227247697501551021713602841301 : Int) * 369360900156925575545416900000000 = (3093227247697501551021713602841301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082F00U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082F00AtanArgument_exact : q11EdgeS002G033082F00U / q11EdgeS002G033082Y = q11EdgeS002G033082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G033082F00U = N3.frac (55485998888959401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181522753906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55485998888959401 : Int) * 15375011417896 * (181522753906250 : Int) = (2642190423283781 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082F00U / q11EdgeS002G033082Y) = N3.frac (2642190423283781) (181522753906250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082F00AtanArgument = N3.frac (2642190423283781) (181522753906250) := rfl
  have hInt10 : (181522753906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (181522753906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2642190423283781 : Int) * 181522753906250 = (2642190423283781 : Int) * 181522753906250 := rfl
  have hBridge13 : (q11EdgeS002G033082F00U / q11EdgeS002G033082Y) = q11EdgeS002G033082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082F00LogK : Int := 3
def q11EdgeS002G033082F00LogDown : Rat := ((35968370941 : Rat) / 34359738368)
def q11EdgeS002G033082F00LogUp : Rat := ((1150987870113 : Rat) / 1099511627776)
def q11EdgeS002G033082F00LogY : Rat := ((1608632573 : Rat) / 70328109309)
theorem q11EdgeS002G033082F00LogK_exact : logRed q11EdgeS002G033082F00LogArgument = q11EdgeS002G033082F00LogK := by
  have hBridge1 : q11EdgeS002G033082F00LogArgument = N3.frac (3093227247697501551021713602841301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (104788338186733031660684185848701 : Int) * 3093227247697501551021713602841301 + (-877554020424014957010184476899513 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082F00LogArgument.num = (3093227247697501551021713602841301 : Int) ∧ q11EdgeS002G033082F00LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (104788338186733031660684185848701) (-877554020424014957010184476899513) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 111 ≤ 3093227247697501551021713602841301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3093227247697501551021713602841301 : Nat) < 2 ^ (111 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3093227247697501551021713602841301 = 111 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2954887201255404604363335200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3093227247697501551021713602841301 : Int) * 1 * (2954887201255404604363335200000000 : Int) = (3093227247697501551021713602841301 : Int) * 369360900156925575545416900000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082F00LogArgument / pow2z (3 : Int)) = N3.frac (3093227247697501551021713602841301) (2954887201255404604363335200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2954887201255404604363335200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2954887201255404604363335199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3093227247697501551021713602841301 : Int) * 3 ≤ (4 : Int) * 2954887201255404604363335200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2539867061929113764388199991476097 rfl
  have hBridge42 : (q11EdgeS002G033082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2954887201255404604363335200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2954887201255404604363335199999999 rfl
  have hInt45 : (2 : Int) * 2954887201255404604363335200000000 ≤ (3093227247697501551021713602841301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3369907340581695444338470408523903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (111 : Int) - 108 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G033082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3093227247697501551021713602841301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G033082F00LogDown_exact : rdn (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK) = q11EdgeS002G033082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogArgument = N3.frac (3093227247697501551021713602841301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2954887201255404604363335200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093227247697501551021713602841301 : Int) * 1 * (2954887201255404604363335200000000 : Int) = (3093227247697501551021713602841301 : Int) * 369360900156925575545416900000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK) = N3.frac (3093227247697501551021713602841301) (2954887201255404604363335200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2954887201255404604363335200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1150987870112 : Int) * 2954887201255404604363335200000000 ≤ (3093227247697501551021713602841301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2789440307215835748202898711576576 rfl
  have hInt18 : (3093227247697501551021713602841301 : Int) * 1099511627776 < ((1150987870112 : Int)+1) * 2954887201255404604363335200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165446894039568856160436488423423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK)) = N3.frac (1150987870112) 1099511627776 := root129_rdn_cert (1150987870112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F00LogDown = N3.frac (35968370941) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150987870112 : Int) * 34359738368 = (35968370941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK)) = q11EdgeS002G033082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F00LogUp_exact : rup (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK) = q11EdgeS002G033082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogArgument = N3.frac (3093227247697501551021713602841301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2954887201255404604363335200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093227247697501551021713602841301 : Int) * 1 * (2954887201255404604363335200000000 : Int) = (3093227247697501551021713602841301 : Int) * 369360900156925575545416900000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK) = N3.frac (3093227247697501551021713602841301) (2954887201255404604363335200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2954887201255404604363335200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1150987870113 : Int)-1) * 2954887201255404604363335200000000 < (3093227247697501551021713602841301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2789440307215835748202898711576575 rfl
  have hInt18 : (3093227247697501551021713602841301 : Int) * 1099511627776 ≤ (1150987870113 : Int) * 2954887201255404604363335200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165446894039568856160436488423424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK)) = N3.frac (1150987870113) 1099511627776 := root129_rup_cert (1150987870113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F00LogUp = N3.frac (1150987870113) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150987870113 : Int) * 1099511627776 = (1150987870113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082F00LogArgument / pow2z q11EdgeS002G033082F00LogK)) = q11EdgeS002G033082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F00LogY_exact : logCoordinate q11EdgeS002G033082F00LogDown = q11EdgeS002G033082F00LogY := by
  have hBridge1 : q11EdgeS002G033082F00LogDown = N3.frac (35968370941) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((35968370941 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (1608632573 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082F00LogDown - (1 : Rat)) = N3.frac (1608632573) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((35968370941 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (70328109309 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082F00LogDown + (1 : Rat)) = N3.frac (70328109309) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1608632573 : Int) * 34359738368 * (70328109309 : Int) = (1608632573 : Int) * 34359738368 * (70328109309 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082F00LogDown - (1 : Rat)) / (q11EdgeS002G033082F00LogDown + (1 : Rat))) = N3.frac (1608632573) (70328109309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082F00LogDown = ((q11EdgeS002G033082F00LogDown - (1 : Rat)) / (q11EdgeS002G033082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082F00LogDown = N3.frac (1608632573) (70328109309) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt23 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1608632573 : Int) * 70328109309 = (1608632573 : Int) * 70328109309 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082F00LogDown = q11EdgeS002G033082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082F00LogH0 : Rat := ((379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684 : Rat) / 379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795)
def q11EdgeS002G033082F00LogH1 : Rat := ((25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641 : Rat) / 76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195)
def q11EdgeS002G033082F00LogH2 : Rat := ((3106743913245700404840676760437985951651266885089894969667566470944 : Rat) / 15527914359527041626137083890483377300961996789285137925773044340595)
def q11EdgeS002G033082F00LogH3 : Rat := ((89735432927508529962249507095598360360609485 : Rat) / 627892417769599134877451638966659746496877599)
def q11EdgeS002G033082F00LogH4 : Rat := ((2015917105094793571676 : Rat) / 18135490849588392344097)
def q11EdgeS002G033082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F00LogP1 : Rat := ((2587698754916600329 : Rat) / 4946042958978652457481)
def q11EdgeS002G033082F00LogP2 : Rat := ((6696184846196923575378736295122908241 : Rat) / 24463340952062303956264349570129600512865361)
def q11EdgeS002G033082F00LogP3 : Rat := ((17327709189195186007709695536964131919805930503137411289 : Rat) / 120996735269041882801068186159610732215288286669754321499530215641)
def q11EdgeS002G033082F00LogP4 : Rat := ((44838891494437317038581244274604348577244589263672789798657720625705714081 : Rat) / 598455050536848592153510441336156294331600605011657330351048503589424504602078513660321)
def q11EdgeS002G033082F00LogP5 : Rat := ((116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649 : Rat) / 2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401)
def q11EdgeS002G033082F00LogP6 : Rat := ((300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521 : Rat) / 14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881)
theorem q11EdgeS002G033082F00LogH6_exact : hsum (q11EdgeS002G033082F00LogY ^ 2) 6 0 = q11EdgeS002G033082F00LogH6 := by
  have hBridge1 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt2 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge6 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge8 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082F00LogH5_exact : hsum (q11EdgeS002G033082F00LogY ^ 2) 5 1 = q11EdgeS002G033082F00LogH5 := by
  have hBridge1 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt2 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge6 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge8 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587698754916600329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4946042958978652457481 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH6)) = q11EdgeS002G033082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 5 0 q11EdgeS002G033082F00LogH6 q11EdgeS002G033082F00LogH5 q11EdgeS002G033082F00LogH6_exact hBridge32
theorem q11EdgeS002G033082F00LogH4_exact : hsum (q11EdgeS002G033082F00LogY ^ 2) 4 2 = q11EdgeS002G033082F00LogH4 := by
  have hBridge1 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt2 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge6 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge8 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogH4 = N3.frac (2015917105094793571676) (18135490849588392344097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54406472548765177032291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587698754916600329 : Int) * (1 : Int) * (54406472548765177032291 : Int) = (2587698754916600329 : Int) * 4946042958978652457481 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH5) = N3.frac (2587698754916600329) (54406472548765177032291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54406472548765177032291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18135490849588392344097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54406472548765177032291 + (2587698754916600329 : Int) * 9) * (18135490849588392344097 : Int) = (2015917105094793571676 : Int) * 9 * 54406472548765177032291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH5)) = N3.frac (2015917105094793571676) (18135490849588392344097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18135490849588392344097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18135490849588392344097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2015917105094793571676 : Int) * 18135490849588392344097 = (2015917105094793571676 : Int) * 18135490849588392344097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH5)) = q11EdgeS002G033082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 4 1 q11EdgeS002G033082F00LogH5 q11EdgeS002G033082F00LogH4 q11EdgeS002G033082F00LogH5_exact hBridge32
theorem q11EdgeS002G033082F00LogH3_exact : hsum (q11EdgeS002G033082F00LogY ^ 2) 3 3 = q11EdgeS002G033082F00LogH3 := by
  have hBridge1 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt2 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge6 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge8 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogH3 = N3.frac (89735432927508529962249507095598360360609485) (627892417769599134877451638966659746496877599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F00LogH4 = N3.frac (2015917105094793571676) (18135490849588392344097) := rfl
  have hInt19 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18135490849588392344097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89698916824228447839635948423808535213839657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587698754916600329 : Int) * (2015917105094793571676 : Int) * (89698916824228447839635948423808535213839657 : Int) = (5216586182868874659079810255689306681404 : Int) * 4946042958978652457481 * 18135490849588392344097 := rfl
  have hBridge23 : ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH4) = N3.frac (5216586182868874659079810255689306681404) (89698916824228447839635948423808535213839657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89698916824228447839635948423808535213839657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (627892417769599134877451638966659746496877599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89698916824228447839635948423808535213839657 + (5216586182868874659079810255689306681404 : Int) * 7) * (627892417769599134877451638966659746496877599 : Int) = (89735432927508529962249507095598360360609485 : Int) * 7 * 89698916824228447839635948423808535213839657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH4)) = N3.frac (89735432927508529962249507095598360360609485) (627892417769599134877451638966659746496877599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (627892417769599134877451638966659746496877599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (627892417769599134877451638966659746496877599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89735432927508529962249507095598360360609485 : Int) * 627892417769599134877451638966659746496877599 = (89735432927508529962249507095598360360609485 : Int) * 627892417769599134877451638966659746496877599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH4)) = q11EdgeS002G033082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 3 2 q11EdgeS002G033082F00LogH4 q11EdgeS002G033082F00LogH3 q11EdgeS002G033082F00LogH4_exact hBridge32
theorem q11EdgeS002G033082F00LogH2_exact : hsum (q11EdgeS002G033082F00LogY ^ 2) 2 4 = q11EdgeS002G033082F00LogH2 := by
  have hBridge1 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt2 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge6 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge8 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogH2 = N3.frac (3106743913245700404840676760437985951651266885089894969667566470944) (15527914359527041626137083890483377300961996789285137925773044340595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F00LogH3 = N3.frac (89735432927508529962249507095598360360609485) (627892417769599134877451638966659746496877599) := rfl
  have hInt19 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (627892417769599134877451638966659746496877599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3105582871905408325227416778096675460192399357857027585154608868119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587698754916600329 : Int) * (89735432927508529962249507095598360360609485 : Int) * (3105582871905408325227416778096675460192399357857027585154608868119 : Int) = (232208268058415922651996468262098291773505446573476902591520565 : Int) * 4946042958978652457481 * 627892417769599134877451638966659746496877599 := rfl
  have hBridge23 : ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH3) = N3.frac (232208268058415922651996468262098291773505446573476902591520565) (3105582871905408325227416778096675460192399357857027585154608868119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3105582871905408325227416778096675460192399357857027585154608868119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15527914359527041626137083890483377300961996789285137925773044340595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3105582871905408325227416778096675460192399357857027585154608868119 + (232208268058415922651996468262098291773505446573476902591520565 : Int) * 5) * (15527914359527041626137083890483377300961996789285137925773044340595 : Int) = (3106743913245700404840676760437985951651266885089894969667566470944 : Int) * 5 * 3105582871905408325227416778096675460192399357857027585154608868119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH3)) = N3.frac (3106743913245700404840676760437985951651266885089894969667566470944) (15527914359527041626137083890483377300961996789285137925773044340595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15527914359527041626137083890483377300961996789285137925773044340595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15527914359527041626137083890483377300961996789285137925773044340595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3106743913245700404840676760437985951651266885089894969667566470944 : Int) * 15527914359527041626137083890483377300961996789285137925773044340595 = (3106743913245700404840676760437985951651266885089894969667566470944 : Int) * 15527914359527041626137083890483377300961996789285137925773044340595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH3)) = q11EdgeS002G033082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 2 3 q11EdgeS002G033082F00LogH3 q11EdgeS002G033082F00LogH2 q11EdgeS002G033082F00LogH3_exact hBridge32
theorem q11EdgeS002G033082F00LogH1_exact : hsum (q11EdgeS002G033082F00LogY ^ 2) 1 5 = q11EdgeS002G033082F00LogH1 := by
  have hBridge1 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt2 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge6 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge8 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogH1 = N3.frac (25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641) (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F00LogH2 = N3.frac (3106743913245700404840676760437985951651266885089894969667566470944) (15527914359527041626137083890483377300961996789285137925773044340595) := rfl
  have hInt19 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15527914359527041626137083890483377300961996789285137925773044340595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587698754916600329 : Int) * (3106743913245700404840676760437985951651266885089894969667566470944 : Int) * (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) = (8039317356150625526463271270414530252557599668449511711139832474846702451672639340576 : Int) * 4946042958978652457481 * 15527914359527041626137083890483377300961996789285137925773044340595 := rfl
  have hBridge23 : ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH2) = N3.frac (8039317356150625526463271270414530252557599668449511711139832474846702451672639340576) (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 + (8039317356150625526463271270414530252557599668449511711139832474846702451672639340576 : Int) * 3) * (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) = (25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641 : Int) * 3 * 76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH2)) = N3.frac (25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641) (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641 : Int) * 76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 = (25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641 : Int) * 76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH2)) = q11EdgeS002G033082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 1 4 q11EdgeS002G033082F00LogH2 q11EdgeS002G033082F00LogH1 q11EdgeS002G033082F00LogH2_exact hBridge32
theorem q11EdgeS002G033082F00LogH0_exact : hsum (q11EdgeS002G033082F00LogY ^ 2) 0 6 = q11EdgeS002G033082F00LogH0 := by
  have hBridge1 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt2 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge6 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge8 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F00LogH0 = N3.frac (379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684) (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F00LogH1 = N3.frac (25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641) (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195) := rfl
  have hInt19 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2587698754916600329 : Int) * (25608616479210229289871076595094878232215472369611568643394881374911339399318364612587641 : Int) * (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) = (66267384978389043527532607553026844087933865684228924015374778284577711769246946596556606711139103281933889 : Int) * 4946042958978652457481 * 76801731485562235993033839971473391105888744309829357395051224627309478090600075919741195 := rfl
  have hBridge23 : ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH1) = N3.frac (66267384978389043527532607553026844087933865684228924015374778284577711769246946596556606711139103281933889) (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 + (66267384978389043527532607553026844087933865684228924015374778284577711769246946596556606711139103281933889 : Int) * 1) * (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) = (379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684 : Int) * 1 * 379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH1)) = N3.frac (379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684) (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684 : Int) * 379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 = (379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684 : Int) * 379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F00LogY ^ 2) * q11EdgeS002G033082F00LogH1)) = q11EdgeS002G033082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 0 5 q11EdgeS002G033082F00LogH1 q11EdgeS002G033082F00LogH0 q11EdgeS002G033082F00LogH1_exact hBridge32
theorem q11EdgeS002G033082F00LogP0_exact : (q11EdgeS002G033082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F00LogP0 := by
  have hBridge1 : q11EdgeS002G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082F00LogP1_exact : (q11EdgeS002G033082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F00LogP1 := by
  have hBridge1 : q11EdgeS002G033082F00LogP1 = N3.frac (2587698754916600329) (4946042958978652457481) := rfl
  have hBridge2 : q11EdgeS002G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt4 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge8 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge10 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2587698754916600329 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 1 * 4946042958978652457481 := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogP0 * (q11EdgeS002G033082F00LogY ^ 2)) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2587698754916600329 : Int) * 4946042958978652457481 = (2587698754916600329 : Int) * 4946042958978652457481 := rfl
  have hBridge19 : (q11EdgeS002G033082F00LogP0 * (q11EdgeS002G033082F00LogY ^ 2)) = q11EdgeS002G033082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 0 q11EdgeS002G033082F00LogP0 q11EdgeS002G033082F00LogP1 q11EdgeS002G033082F00LogP0_exact hBridge19
theorem q11EdgeS002G033082F00LogP2_exact : (q11EdgeS002G033082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F00LogP2 := by
  have hBridge1 : q11EdgeS002G033082F00LogP2 = N3.frac (6696184846196923575378736295122908241) (24463340952062303956264349570129600512865361) := rfl
  have hBridge2 : q11EdgeS002G033082F00LogP1 = N3.frac (2587698754916600329) (4946042958978652457481) := rfl
  have hBridge3 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt4 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge8 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge10 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge9.trans hBridge8
  have hInt11 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24463340952062303956264349570129600512865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2587698754916600329 : Int) * (2587698754916600329 : Int) * (24463340952062303956264349570129600512865361 : Int) = (6696184846196923575378736295122908241 : Int) * 4946042958978652457481 * 4946042958978652457481 := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogP1 * (q11EdgeS002G033082F00LogY ^ 2)) = N3.frac (6696184846196923575378736295122908241) (24463340952062303956264349570129600512865361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24463340952062303956264349570129600512865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24463340952062303956264349570129600512865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6696184846196923575378736295122908241 : Int) * 24463340952062303956264349570129600512865361 = (6696184846196923575378736295122908241 : Int) * 24463340952062303956264349570129600512865361 := rfl
  have hBridge19 : (q11EdgeS002G033082F00LogP1 * (q11EdgeS002G033082F00LogY ^ 2)) = q11EdgeS002G033082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 1 q11EdgeS002G033082F00LogP1 q11EdgeS002G033082F00LogP2 q11EdgeS002G033082F00LogP1_exact hBridge19
theorem q11EdgeS002G033082F00LogP3_exact : (q11EdgeS002G033082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F00LogP3 := by
  have hBridge1 : q11EdgeS002G033082F00LogP3 = N3.frac (17327709189195186007709695536964131919805930503137411289) (120996735269041882801068186159610732215288286669754321499530215641) := rfl
  have hBridge2 : q11EdgeS002G033082F00LogP2 = N3.frac (6696184846196923575378736295122908241) (24463340952062303956264349570129600512865361) := rfl
  have hBridge3 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt4 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge8 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge10 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge9.trans hBridge8
  have hInt11 : (24463340952062303956264349570129600512865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120996735269041882801068186159610732215288286669754321499530215641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6696184846196923575378736295122908241 : Int) * (2587698754916600329 : Int) * (120996735269041882801068186159610732215288286669754321499530215641 : Int) = (17327709189195186007709695536964131919805930503137411289 : Int) * 24463340952062303956264349570129600512865361 * 4946042958978652457481 := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogP2 * (q11EdgeS002G033082F00LogY ^ 2)) = N3.frac (17327709189195186007709695536964131919805930503137411289) (120996735269041882801068186159610732215288286669754321499530215641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120996735269041882801068186159610732215288286669754321499530215641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120996735269041882801068186159610732215288286669754321499530215641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17327709189195186007709695536964131919805930503137411289 : Int) * 120996735269041882801068186159610732215288286669754321499530215641 = (17327709189195186007709695536964131919805930503137411289 : Int) * 120996735269041882801068186159610732215288286669754321499530215641 := rfl
  have hBridge19 : (q11EdgeS002G033082F00LogP2 * (q11EdgeS002G033082F00LogY ^ 2)) = q11EdgeS002G033082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 2 q11EdgeS002G033082F00LogP2 q11EdgeS002G033082F00LogP3 q11EdgeS002G033082F00LogP2_exact hBridge19
theorem q11EdgeS002G033082F00LogP4_exact : (q11EdgeS002G033082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F00LogP4 := by
  have hBridge1 : q11EdgeS002G033082F00LogP4 = N3.frac (44838891494437317038581244274604348577244589263672789798657720625705714081) (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321) := rfl
  have hBridge2 : q11EdgeS002G033082F00LogP3 = N3.frac (17327709189195186007709695536964131919805930503137411289) (120996735269041882801068186159610732215288286669754321499530215641) := rfl
  have hBridge3 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt4 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge8 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge10 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge9.trans hBridge8
  have hInt11 : (120996735269041882801068186159610732215288286669754321499530215641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17327709189195186007709695536964131919805930503137411289 : Int) * (2587698754916600329 : Int) * (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 : Int) = (44838891494437317038581244274604348577244589263672789798657720625705714081 : Int) * 120996735269041882801068186159610732215288286669754321499530215641 * 4946042958978652457481 := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogP3 * (q11EdgeS002G033082F00LogY ^ 2)) = N3.frac (44838891494437317038581244274604348577244589263672789798657720625705714081) (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44838891494437317038581244274604348577244589263672789798657720625705714081 : Int) * 598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 = (44838891494437317038581244274604348577244589263672789798657720625705714081 : Int) * 598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 := rfl
  have hBridge19 : (q11EdgeS002G033082F00LogP3 * (q11EdgeS002G033082F00LogY ^ 2)) = q11EdgeS002G033082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 3 q11EdgeS002G033082F00LogP3 q11EdgeS002G033082F00LogP4 q11EdgeS002G033082F00LogP3_exact hBridge19
theorem q11EdgeS002G033082F00LogP5_exact : (q11EdgeS002G033082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F00LogP5 := by
  have hBridge1 : q11EdgeS002G033082F00LogP5 = N3.frac (116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649) (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401) := rfl
  have hBridge2 : q11EdgeS002G033082F00LogP4 = N3.frac (44838891494437317038581244274604348577244589263672789798657720625705714081) (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321) := rfl
  have hBridge3 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt4 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge8 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge10 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge9.trans hBridge8
  have hInt11 : (598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44838891494437317038581244274604348577244589263672789798657720625705714081 : Int) * (2587698754916600329 : Int) * (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 : Int) = (116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649 : Int) * 598455050536848592153510441336156294331600605011657330351048503589424504602078513660321 * 4946042958978652457481 := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogP4 * (q11EdgeS002G033082F00LogY ^ 2)) = N3.frac (116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649) (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649 : Int) * 2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 = (116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649 : Int) * 2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 := rfl
  have hBridge19 : (q11EdgeS002G033082F00LogP4 * (q11EdgeS002G033082F00LogY ^ 2)) = q11EdgeS002G033082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 4 q11EdgeS002G033082F00LogP4 q11EdgeS002G033082F00LogP5 q11EdgeS002G033082F00LogP4_exact hBridge19
theorem q11EdgeS002G033082F00LogP6_exact : (q11EdgeS002G033082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F00LogP6 := by
  have hBridge1 : q11EdgeS002G033082F00LogP6 = N3.frac (300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521) (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881) := rfl
  have hBridge2 : q11EdgeS002G033082F00LogP5 = N3.frac (116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649) (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401) := rfl
  have hBridge3 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hInt4 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge8 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge10 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge9.trans hBridge8
  have hInt11 : (2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116029543691995985927636202204604180851649208641580928058242841413416287181995898457824532649 : Int) * (2587698754916600329 : Int) * (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 : Int) = (300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521 : Int) * 2959984388972993604632887296406416037780810731952774529102727970095632260722566965524082617483698975129311401 * 4946042958978652457481 := rfl
  have hBridge15 : (q11EdgeS002G033082F00LogP5 * (q11EdgeS002G033082F00LogY ^ 2)) = N3.frac (300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521) (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521 : Int) * 14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 = (300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521 : Int) * 14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 := rfl
  have hBridge19 : (q11EdgeS002G033082F00LogP5 * (q11EdgeS002G033082F00LogY ^ 2)) = q11EdgeS002G033082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00LogY ^ 2) 5 q11EdgeS002G033082F00LogP5 q11EdgeS002G033082F00LogP6 q11EdgeS002G033082F00LogP5_exact hBridge19
def q11EdgeS002G033082F00LogPositive : QI := ⟨((2336677742253 : Rat) / 1099511627776), ((2336677742255 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082F00LogPositive_exact : logPos q11EdgeS002G033082F00LogArgument q11EdgeS002G033082F00LogK = q11EdgeS002G033082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082F00LogArgument q11EdgeS002G033082F00LogK q11EdgeS002G033082F00LogDown q11EdgeS002G033082F00LogUp q11EdgeS002G033082F00LogY q11EdgeS002G033082F00LogH0 q11EdgeS002G033082F00LogP6 q11EdgeS002G033082F00LogPositive
    q11EdgeS002G033082F00LogDown_exact q11EdgeS002G033082F00LogUp_exact q11EdgeS002G033082F00LogY_exact q11EdgeS002G033082F00LogH0_exact q11EdgeS002G033082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F00LogDown = N3.frac (35968370941) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G033082F00LogUp = N3.frac (1150987870113) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082F00LogY = N3.frac (1608632573) (70328109309) := rfl
  have hBridge7 : q11EdgeS002G033082F00LogH0 = N3.frac (379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684) (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795) := rfl
  have hBridge8 : q11EdgeS002G033082F00LogP6 = N3.frac (300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521) (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (35968370941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35968370940 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (70328109309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70328109308 rfl
  have hInt15 : (0 : Int) * 70328109309 ≤ (1608632573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1608632573 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G033082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1608632573 : Int) * (379930930636512568304748068979709751692625311132956960158865464273890717837832007522187159183785840911543563684 : Int) * (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 : Int) = (611169270512097740498905134319611982658498959372734099918614240555748402156288699002171284465373997146504988250582278932 : Int) * 70328109309 * 379864663251534179261220536372156724848537377267272731234850089495606140126062760575590602577074701808261629795 := rfl
  have hBridge21 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0) = N3.frac (611169270512097740498905134319611982658498959372734099918614240555748402156288699002171284465373997146504988250582278932) (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (611169270512097740498905134319611982658498959372734099918614240555748402156288699002171284465373997146504988250582278932 : Int) * (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 : Int) = (1222338541024195480997810268639223965316997918745468199837228481111496804312577398004342568930747994293009976501164557864 : Int) * 1 * 26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) = N3.frac (1222338541024195480997810268639223965316997918745468199837228481111496804312577398004342568930747994293009976501164557864) (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1029618285372582678542309333728178638682518355066272682392337378193877749104113830112908892315854268753027298383007842525422180421116385661229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1608632573 : Int) * (300249505745319290479749129978097004986054033530302164959941361893227644825589151517398988089542178596344641521 : Int) * (1029618285372582678542309333728178638682518355066272682392337378193877749104113830112908892315854268753027298383007842525422180421116385661229 : Int) = (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533 : Int) * 70328109309 * 14640209945766603866747344776513884409144685983815727412680434898023823811539597522054421483180189452418644692773505860343961040881 := rfl
  have hBridge31 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) = N3.frac (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533) (1029618285372582678542309333728178638682518355066272682392337378193877749104113830112908892315854268753027298383007842525422180421116385661229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (70328109309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1608632573 : Int) * (1608632573 : Int) * (4946042958978652457481 : Int) = (2587698754916600329 : Int) * 70328109309 * 70328109309 := rfl
  have hBridge36 : (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) = N3.frac (2587698754916600329) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G033082F00LogY ^ 2) = (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogY) := pow_two q11EdgeS002G033082F00LogY
  have hBridge38 : (q11EdgeS002G033082F00LogY ^ 2) = N3.frac (2587698754916600329) (4946042958978652457481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4946042958978652457481 - (2587698754916600329 : Int) * 1) * (4946042958978652457481 : Int) = (4943455260223735857152 : Int) * 1 * 4946042958978652457481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2)) = N3.frac (4943455260223735857152) (4946042958978652457481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1029618285372582678542309333728178638682518355066272682392337378193877749104113830112908892315854268753027298383007842525422180421116385661229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4946042958978652457481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1029079603849353818813178912048972585002664653881533909653709026713938611766614327198681089850966894715418854778257729030654832197550806663168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4943455260223735857152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533 : Int) * 4946042958978652457481 * (1029079603849353818813178912048972585002664653881533909653709026713938611766614327198681089850966894715418854778257729030654832197550806663168 : Int) = (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533 : Int) * 1029618285372582678542309333728178638682518355066272682392337378193877749104113830112908892315854268753027298383007842525422180421116385661229 * (4943455260223735857152 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))) = N3.frac (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533) (1029079603849353818813178912048972585002664653881533909653709026713938611766614327198681089850966894715418854778257729030654832197550806663168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1029079603849353818813178912048972585002664653881533909653709026713938611766614327198681089850966894715418854778257729030654832197550806663168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533 : Int) * (514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 : Int) = (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533 : Int) * 1 * 1029079603849353818813178912048972585002664653881533909653709026713938611766614327198681089850966894715418854778257729030654832197550806663168 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2)))) = N3.frac (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533) (514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G033082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G033082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G033082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G033082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1150987870113 : Int) * 34359738368 - (35968370941 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS002G033082F00LogUp - q11EdgeS002G033082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1150987870112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (35968370941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1150987870112 : Int) = (1 : Int) * 1099511627776 * (35968370941 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G033082F00LogUp - q11EdgeS002G033082F00LogDown) / q11EdgeS002G033082F00LogDown) = N3.frac (1) (1150987870112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1222338541024195480997810268639223965316997918745468199837228481111496804312577398004342568930747994293009976501164557864 : Int) * 514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 - (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533 : Int) * 26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655) * (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) = (9063863835600398848333291482385159711144027930809250950362884159774042272922136150033496763284543999477455694734155094727637479882252500904787 : Int) * 26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 * 514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) = N3.frac (9063863835600398848333291482385159711144027930809250950362884159774042272922136150033496763284543999477455694734155094727637479882252500904787) (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G033082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9063863835600398848333291482385159711144027930809250950362884159774042272922136150033496763284543999477455694734155094727637479882252500904787 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840) * (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 : Int) = (40149374755764685662161674466899178782243813623880678356368446201070692798006810531152902274860139427939915497960679690519926271400482453633665540533710073059 : Int) * 198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) + ((q11EdgeS002G033082F00LogK : Rat) * L2.lo)) = N3.frac (40149374755764685662161674466899178782243813623880678356368446201070692798006810531152902274860139427939915497960679690519926271400482453633665540533710073059) (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1222338541024195480997810268639223965316997918745468199837228481111496804312577398004342568930747994293009976501164557864 : Int) * 514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 + (482991134969071252950973247351177618774309929074878245086980914911426937570517613046320388478076589147463409084688863533 : Int) * 26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655) * (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) = (9063863835600398848705194656311344575916277331269657716819102805161698521639111454515295505213842561523122393862274068371184304877462925825197 : Int) * 26715163559780371121032718746736648449227373137224928350599515644275421297997312865554431655273686726230003859493251261655 * 514539801924676909406589456024486292501332326940766954826854513356969305883307163599340544925483447357709427389128864515327416098775403331584 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) = N3.frac (9063863835600398848705194656311344575916277331269657716819102805161698521639111454515295505213842561523122393862274068371184304877462925825197) (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1150987870112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9063863835600398848705194656311344575916277331269657716819102805161698521639111454515295505213842561523122393862274068371184304877462925825197 : Int) * 1150987870112 + (1 : Int) * 198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840) * (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) = (9063863835772509979400016108672712153061077348990778742957657786354350734167516410652575998793997054824023839490034826296900244829741371577517 : Int) * 198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 * 1150987870112 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) + ((q11EdgeS002G033082F00LogUp - q11EdgeS002G033082F00LogDown) / q11EdgeS002G033082F00LogDown)) = N3.frac (9063863835772509979400016108672712153061077348990778742957657786354350734167516410652575998793997054824023839490034826296900244829741371577517) (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G033082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9063863835772509979400016108672712153061077348990778742957657786354350734167516410652575998793997054824023839490034826296900244829741371577517 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840) * (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 : Int) = (40149374755781099458744947219423607557295088900054251798868924226907341194886998254650901350158894389840989571193789461606372762029862938137214464559635288861 : Int) * 198097823741000610121536940569427222613012945872195277608338987642433182765073257985746109796311127232718129544814612838401055198028530282659840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) + ((q11EdgeS002G033082F00LogUp - q11EdgeS002G033082F00LogDown) / q11EdgeS002G033082F00LogDown)) + ((q11EdgeS002G033082F00LogK : Rat) * L2.hi)) = N3.frac (40149374755781099458744947219423607557295088900054251798868924226907341194886998254650901350158894389840989571193789461606372762029862938137214464559635288861) (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2336677742253 : Int) * 18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 ≤ (40149374755764685662161674466899178782243813623880678356368446201070692798006810531152902274860139427939915497960679690519926271400482453633665540533710073059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4745420402877671431107442900136078813597757783829586689670365951908940398437989692356900237713972676835041257602706930709787897806660913778470229548973686784 rfl
  have hInt114 : (40149374755764685662161674466899178782243813623880678356368446201070692798006810531152902274860139427939915497960679690519926271400482453633665540533710073059 : Int) * 1099511627776 < ((2336677742253 : Int)+1) * 18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14146660260898784459694648752679475100759708520205149715543847194532822789454281157418996768922754392325241787671513806595000233719192270221529770451026313215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) + ((q11EdgeS002G033082F00LogK : Rat) * L2.lo))) = N3.frac (2336677742253) 1099511627776 := root129_rdn_cert (2336677742253 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2336677742255 : Int)-1) * 18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 < (40149374755781099458744947219423607557295088900054251798868924226907341194886998254650901350158894389840989571193789461606372762029862938137214464559635288861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3900499938359586801828046908521941669509975958179384130228415935383261118282486803257864897084063350961913718078007116837867013225428434376859480450071003135 rfl
  have hInt118 : (40149374755781099458744947219423607557295088900054251798868924226907341194886998254650901350158894389840989571193789461606372762029862938137214464559635288861 : Int) * 1099511627776 ≤ (2336677742255 : Int) * 18892080663776455890802091652815553914357466304034736405214213146441763187892270849775897006636727069160283045274220737304788131525853184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14991580725416869088974044744293612244847490345855352274985797211058502069609784046518032109552663718198369327196213620466921118300424749623140519549928996864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) + ((q11EdgeS002G033082F00LogUp - q11EdgeS002G033082F00LogDown) / q11EdgeS002G033082F00LogDown)) + ((q11EdgeS002G033082F00LogK : Rat) * L2.hi))) = N3.frac (2336677742255) 1099511627776 := root129_rup_cert (2336677742255 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G033082F00LogPositive.lo = N3.frac (2336677742253) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G033082F00LogPositive.hi = N3.frac (2336677742255) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2336677742253 : Int) * 1099511627776 = (2336677742253 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) + ((q11EdgeS002G033082F00LogK : Rat) * L2.lo))) = q11EdgeS002G033082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2336677742255 : Int) * 1099511627776 = (2336677742255 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F00LogY * q11EdgeS002G033082F00LogP6) / ((1 : Rat) - (q11EdgeS002G033082F00LogY ^ 2))))) + ((q11EdgeS002G033082F00LogUp - q11EdgeS002G033082F00LogDown) / q11EdgeS002G033082F00LogDown)) + ((q11EdgeS002G033082F00LogK : Rat) * L2.hi))) = q11EdgeS002G033082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G033082F00LogValue : QI := ⟨((2336677742253 : Rat) / 1099511627776), ((2336677742255 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082F00LogValue_exact : logI q11EdgeS002G033082F00LogArgument = q11EdgeS002G033082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082F00LogArgument q11EdgeS002G033082F00LogK q11EdgeS002G033082F00LogPositive q11EdgeS002G033082F00LogValue q11EdgeS002G033082F00LogK_exact q11EdgeS002G033082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F00LogArgument = N3.frac (3093227247697501551021713602841301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (3093227247697501551021713602841301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3093227247697501551021713602841300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F00LogPositive.lo = N3.frac (2336677742253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G033082F00LogPositive.hi = N3.frac (2336677742255) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G033082F00LogValue.lo = N3.frac (2336677742253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G033082F00LogValue.hi = N3.frac (2336677742255) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2336677742253 : Int) * 1099511627776 = (2336677742253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G033082F00LogPositive.lo = q11EdgeS002G033082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2336677742255 : Int) * 1099511627776 = (2336677742255 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G033082F00LogPositive.hi = q11EdgeS002G033082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082F00AtanMagnitude : Rat := ((2642190423283781 : Rat) / 181522753906250)
def q11EdgeS002G033082F00AtanReduced : Rat := ((181522753906250 : Rat) / 2642190423283781)
def q11EdgeS002G033082F00AtanRatio : Rat := ((181522753906250 : Rat) / 2642190423283781)
def q11EdgeS002G033082F00AtanDown : Rat := ((37769113245 : Rat) / 549755813888)
def q11EdgeS002G033082F00AtanUp : Rat := ((75538226491 : Rat) / 1099511627776)
def q11EdgeS002G033082F00AtanIndex : Nat := 0
theorem q11EdgeS002G033082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082F00AtanArgument = q11EdgeS002G033082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082F00AtanArgument = N3.frac (2642190423283781) (181522753906250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (181522753906250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181522753906249 rfl
  have hInt5 : (0 : Int) * 181522753906250 ≤ (2642190423283781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2642190423283781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082F00AtanMagnitude = N3.frac (2642190423283781) (181522753906250) := rfl
  have hInt8 : (181522753906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (181522753906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2642190423283781 : Int) * 181522753906250 = (2642190423283781 : Int) * 181522753906250 := rfl
  have hBridge11 : q11EdgeS002G033082F00AtanArgument = q11EdgeS002G033082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082F00AtanMagnitude = q11EdgeS002G033082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G033082F00AtanMagnitude = N3.frac (2642190423283781) (181522753906250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (181522753906250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181522753906249 rfl
  have hInt5 : (1 : Int) * 181522753906250 < (2642190423283781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2460667669377530 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (181522753906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 181522753906250 * (2642190423283781 : Int) = (181522753906250 : Int) * 1 * (2642190423283781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082F00AtanMagnitude) = N3.frac (181522753906250) (2642190423283781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082F00AtanReduced = N3.frac (181522753906250) (2642190423283781) := rfl
  have hInt14 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (181522753906250 : Int) * 2642190423283781 = (181522753906250 : Int) * 2642190423283781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082F00AtanMagnitude) = q11EdgeS002G033082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082F00AtanIndex_exact : atIdx q11EdgeS002G033082F00AtanReduced = q11EdgeS002G033082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G033082F00AtanReduced = N3.frac (181522753906250) (2642190423283781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2642190423283781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2642190423283780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (181522753906250 : Int) * 8 < (1 : Int) * 2642190423283781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190008392033780 rfl
  have hBridge13 : q11EdgeS002G033082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082F00AtanIndex]
theorem q11EdgeS002G033082F00AtanRatio_exact : (q11EdgeS002G033082F00AtanReduced - (q11EdgeS002G033082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082F00AtanReduced * ((q11EdgeS002G033082F00AtanIndex : Rat) / 4)) = q11EdgeS002G033082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G033082F00AtanReduced = N3.frac (181522753906250) (2642190423283781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((181522753906250 : Int) * 1 - (0 : Int) * 2642190423283781) * (2642190423283781 : Int) = (181522753906250 : Int) * 2642190423283781 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082F00AtanReduced - ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (181522753906250) (2642190423283781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181522753906250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2642190423283781 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082F00AtanReduced * ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082F00AtanReduced * ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (181522753906250 : Int) * 1 * (2642190423283781 : Int) = (181522753906250 : Int) * 2642190423283781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F00AtanReduced - ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F00AtanReduced * ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (181522753906250) (2642190423283781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082F00AtanRatio = N3.frac (181522753906250) (2642190423283781) := rfl
  have hInt35 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2642190423283781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (181522753906250 : Int) * 2642190423283781 = (181522753906250 : Int) * 2642190423283781 := rfl
  have hBridge38 : ((q11EdgeS002G033082F00AtanReduced - ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F00AtanReduced * ((q11EdgeS002G033082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082F00AtanDown_exact : rdn q11EdgeS002G033082F00AtanRatio = q11EdgeS002G033082F00AtanDown := by
  have hBridge1 : q11EdgeS002G033082F00AtanRatio = N3.frac (181522753906250) (2642190423283781) := rfl
  have hInt2 : 0 < (2642190423283781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75538226490 : Int) * 2642190423283781 ≤ (181522753906250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2123981278441310 rfl
  have hInt4 : (181522753906250 : Int) * 1099511627776 < ((75538226490 : Int)+1) * 2642190423283781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518209144842470 rfl
  have hBridge5 : (rdn q11EdgeS002G033082F00AtanRatio) = N3.frac (75538226490) 1099511627776 := root129_rdn_cert (75538226490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75538226490 : Int) * 549755813888 = (37769113245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082F00AtanRatio) = q11EdgeS002G033082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082F00AtanUp_exact : rup q11EdgeS002G033082F00AtanRatio = q11EdgeS002G033082F00AtanUp := by
  have hBridge1 : q11EdgeS002G033082F00AtanRatio = N3.frac (181522753906250) (2642190423283781) := rfl
  have hInt2 : 0 < (2642190423283781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75538226491 : Int)-1) * 2642190423283781 < (181522753906250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123981278441309 rfl
  have hInt4 : (181522753906250 : Int) * 1099511627776 ≤ (75538226491 : Int) * 2642190423283781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518209144842471 rfl
  have hBridge5 : (rup q11EdgeS002G033082F00AtanRatio) = N3.frac (75538226491) 1099511627776 := root129_rup_cert (75538226491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F00AtanUp = N3.frac (75538226491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75538226491 : Int) * 1099511627776 = (75538226491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082F00AtanRatio) = q11EdgeS002G033082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082F00AtanH0 : Rat := ((193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G033082F00AtanH1 : Rat := ((640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G033082F00AtanH2 : Rat := ((2118597442242286357089314155441276598983120649625803507942840021949174293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G033082F00AtanH3 : Rat := ((1001108021011939473489385894009283467716505106871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G033082F00AtanH4 : Rat := ((3311707450702407520571759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G033082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F00AtanP1 : Rat := ((1426505915313634430025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G033082F00AtanP2 : Rat := ((2034919126424789964254998751447106621500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G033082F00AtanP3 : Rat := ((2902824171029816387005604203726369062373507667866626932056265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G033082F00AtanP4 : Rat := ((4140895851089430321771153114583437999865276369449907500747882572428453145526875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G033082F00AtanP5 : Rat := ((5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G033082F00AtanP6 : Rat := ((8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G033082F00AtanH6_exact : hsum (-q11EdgeS002G033082F00AtanDown ^ 2) 6 0 = q11EdgeS002G033082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge8 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (-1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082F00AtanH5_exact : hsum (-q11EdgeS002G033082F00AtanDown ^ 2) 5 1 = q11EdgeS002G033082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge8 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (-1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1426505915313634430025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH6)) = q11EdgeS002G033082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F00AtanDown ^ 2) 5 0 q11EdgeS002G033082F00AtanH6 q11EdgeS002G033082F00AtanH5 q11EdgeS002G033082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd082e123bccb8f7 : q11EdgeS002G033082F00AtanH4 = N3.frac (3311707450702407520571759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanH4_exact : hsum (-q11EdgeS002G033082F00AtanDown ^ 2) 4 2 = q11EdgeS002G033082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge8 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (-1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F00AtanH4 = N3.frac (3311707450702407520571759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd082e123bccb8f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1426505915313634430025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1426505915313634430025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH5) = N3.frac (-1426505915313634430025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1426505915313634430025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311707450702407520571759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH5)) = N3.frac (3311707450702407520571759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311707450702407520571759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311707450702407520571759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH5)) = q11EdgeS002G033082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F00AtanDown ^ 2) 4 1 q11EdgeS002G033082F00AtanH5 q11EdgeS002G033082F00AtanH4 q11EdgeS002G033082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99ad427234c8924f : q11EdgeS002G033082F00AtanH3 = N3.frac (1001108021011939473489385894009283467716505106871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanH3_exact : hsum (-q11EdgeS002G033082F00AtanDown ^ 2) 3 3 = q11EdgeS002G033082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge8 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (-1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F00AtanH3 = N3.frac (1001108021011939473489385894009283467716505106871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99ad427234c8924f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F00AtanH4 = N3.frac (3311707450702407520571759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd082e123bccb8f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1426505915313634430025 : Int) * (3311707450702407520571759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-524907807579468967949632640451586899564073775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH4) = N3.frac (-524907807579468967949632640451586899564073775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-524907807579468967949632640451586899564073775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001108021011939473489385894009283467716505106871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH4)) = N3.frac (1001108021011939473489385894009283467716505106871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001108021011939473489385894009283467716505106871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001108021011939473489385894009283467716505106871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH4)) = q11EdgeS002G033082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F00AtanDown ^ 2) 3 2 q11EdgeS002G033082F00AtanH4 q11EdgeS002G033082F00AtanH3 q11EdgeS002G033082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56e814de8eaad801 : q11EdgeS002G033082F00AtanH2 = N3.frac (2118597442242286357089314155441276598983120649625803507942840021949174293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanH2_exact : hsum (-q11EdgeS002G033082F00AtanDown ^ 2) 2 4 = q11EdgeS002G033082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge8 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (-1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F00AtanH2 = N3.frac (2118597442242286357089314155441276598983120649625803507942840021949174293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56e814de8eaad801
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F00AtanH3 = N3.frac (1001108021011939473489385894009283467716505106871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99ad427234c8924f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1426505915313634430025 : Int) * (1001108021011939473489385894009283467716505106871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1428086513841457888118130028009448074364182760535110209443487796201775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH3) = N3.frac (-1428086513841457888118130028009448074364182760535110209443487796201775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1428086513841457888118130028009448074364182760535110209443487796201775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118597442242286357089314155441276598983120649625803507942840021949174293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH3)) = N3.frac (2118597442242286357089314155441276598983120649625803507942840021949174293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118597442242286357089314155441276598983120649625803507942840021949174293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118597442242286357089314155441276598983120649625803507942840021949174293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH3)) = q11EdgeS002G033082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F00AtanDown ^ 2) 2 3 q11EdgeS002G033082F00AtanH3 q11EdgeS002G033082F00AtanH2 q11EdgeS002G033082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_627b6b5ac437124e : q11EdgeS002G033082F00AtanH1 = N3.frac (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanH1_exact : hsum (-q11EdgeS002G033082F00AtanDown ^ 2) 1 5 = q11EdgeS002G033082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge8 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (-1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F00AtanH1 = N3.frac (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_627b6b5ac437124e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F00AtanH2 = N3.frac (2118597442242286357089314155441276598983120649625803507942840021949174293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56e814de8eaad801
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1426505915313634430025 : Int) * (2118597442242286357089314155441276598983120649625803507942840021949174293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-604438356705391490552358233117750233352098726066058556049881477191105029778846172780887469465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH2) = N3.frac (-604438356705391490552358233117750233352098726066058556049881477191105029778846172780887469465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-604438356705391490552358233117750233352098726066058556049881477191105029778846172780887469465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH2)) = N3.frac (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH2)) = q11EdgeS002G033082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F00AtanDown ^ 2) 1 4 q11EdgeS002G033082F00AtanH2 q11EdgeS002G033082F00AtanH1 q11EdgeS002G033082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7243e6732664bc33 : q11EdgeS002G033082F00AtanH0 = N3.frac (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanH0_exact : hsum (-q11EdgeS002G033082F00AtanDown ^ 2) 0 6 = q11EdgeS002G033082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge8 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (-1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F00AtanH0 = N3.frac (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7243e6732664bc33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F00AtanH1 = N3.frac (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_627b6b5ac437124e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1426505915313634430025 : Int) * (640651535577970061248720547859457346270288423436888790292483964171203711805621751918251402802997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-304631068385579205089949932269937767311058754464009152608802474078521709568320919011456254769715176446676550485594975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH1) = N3.frac (-304631068385579205089949932269937767311058754464009152608802474078521709568320919011456254769715176446676550485594975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-304631068385579205089949932269937767311058754464009152608802474078521709568320919011456254769715176446676550485594975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH1)) = N3.frac (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F00AtanDown ^ 2)) * q11EdgeS002G033082F00AtanH1)) = q11EdgeS002G033082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F00AtanDown ^ 2) 0 5 q11EdgeS002G033082F00AtanH1 q11EdgeS002G033082F00AtanH0 q11EdgeS002G033082F00AtanH1_exact hBridge33
theorem q11EdgeS002G033082F00AtanP0_exact : (q11EdgeS002G033082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c899b9fb0d109d6 : q11EdgeS002G033082F00AtanP1 = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanP1_exact : (q11EdgeS002G033082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G033082F00AtanP1 = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c899b9fb0d109d6
  have hBridge2 : q11EdgeS002G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge10 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1426505915313634430025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00AtanP0 * (q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1426505915313634430025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1426505915313634430025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F00AtanP0 * (q11EdgeS002G033082F00AtanDown ^ 2)) = q11EdgeS002G033082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00AtanDown ^ 2) 0 q11EdgeS002G033082F00AtanP0 q11EdgeS002G033082F00AtanP1 q11EdgeS002G033082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_656f47d6b69854cd : q11EdgeS002G033082F00AtanP2 = N3.frac (2034919126424789964254998751447106621500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanP2_exact : (q11EdgeS002G033082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G033082F00AtanP2 = N3.frac (2034919126424789964254998751447106621500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_656f47d6b69854cd
  have hBridge2 : q11EdgeS002G033082F00AtanP1 = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c899b9fb0d109d6
  have hBridge3 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge10 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1426505915313634430025 : Int) * (1426505915313634430025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2034919126424789964254998751447106621500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00AtanP1 * (q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (2034919126424789964254998751447106621500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2034919126424789964254998751447106621500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2034919126424789964254998751447106621500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F00AtanP1 * (q11EdgeS002G033082F00AtanDown ^ 2)) = q11EdgeS002G033082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00AtanDown ^ 2) 1 q11EdgeS002G033082F00AtanP1 q11EdgeS002G033082F00AtanP2 q11EdgeS002G033082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3d6d6394e22cb7ed : q11EdgeS002G033082F00AtanP3 = N3.frac (2902824171029816387005604203726369062373507667866626932056265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanP3_exact : (q11EdgeS002G033082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G033082F00AtanP3 = N3.frac (2902824171029816387005604203726369062373507667866626932056265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d6d6394e22cb7ed
  have hBridge2 : q11EdgeS002G033082F00AtanP2 = N3.frac (2034919126424789964254998751447106621500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_656f47d6b69854cd
  have hBridge3 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge10 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2034919126424789964254998751447106621500625 : Int) * (1426505915313634430025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2902824171029816387005604203726369062373507667866626932056265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00AtanP2 * (q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (2902824171029816387005604203726369062373507667866626932056265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2902824171029816387005604203726369062373507667866626932056265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2902824171029816387005604203726369062373507667866626932056265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F00AtanP2 * (q11EdgeS002G033082F00AtanDown ^ 2)) = q11EdgeS002G033082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00AtanDown ^ 2) 2 q11EdgeS002G033082F00AtanP2 q11EdgeS002G033082F00AtanP3 q11EdgeS002G033082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d668e5ee80dee3ea : q11EdgeS002G033082F00AtanP4 = N3.frac (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanP4_exact : (q11EdgeS002G033082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G033082F00AtanP4 = N3.frac (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d668e5ee80dee3ea
  have hBridge2 : q11EdgeS002G033082F00AtanP3 = N3.frac (2902824171029816387005604203726369062373507667866626932056265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d6d6394e22cb7ed
  have hBridge3 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge10 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2902824171029816387005604203726369062373507667866626932056265625 : Int) * (1426505915313634430025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00AtanP3 * (q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F00AtanP3 * (q11EdgeS002G033082F00AtanDown ^ 2)) = q11EdgeS002G033082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00AtanDown ^ 2) 3 q11EdgeS002G033082F00AtanP3 q11EdgeS002G033082F00AtanP4 q11EdgeS002G033082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_978108b7771f0195 : q11EdgeS002G033082F00AtanP5 = N3.frac (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanP5_exact : (q11EdgeS002G033082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G033082F00AtanP5 = N3.frac (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_978108b7771f0195
  have hBridge2 : q11EdgeS002G033082F00AtanP4 = N3.frac (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d668e5ee80dee3ea
  have hBridge3 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge10 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4140895851089430321771153114583437999865276369449907500747882572428453145526875390625 : Int) * (1426505915313634430025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00AtanP4 * (q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F00AtanP4 * (q11EdgeS002G033082F00AtanDown ^ 2)) = q11EdgeS002G033082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00AtanDown ^ 2) 4 q11EdgeS002G033082F00AtanP4 q11EdgeS002G033082F00AtanP5 q11EdgeS002G033082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_78ff3b06673faac7 : q11EdgeS002G033082F00AtanP6 = N3.frac (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanP6_exact : (q11EdgeS002G033082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G033082F00AtanP6 = N3.frac (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_78ff3b06673faac7
  have hBridge2 : q11EdgeS002G033082F00AtanP5 = N3.frac (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_978108b7771f0195
  have hBridge3 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37769113245 : Int) * (37769113245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1426505915313634430025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F00AtanDown ^ 2) = (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanDown) := pow_two q11EdgeS002G033082F00AtanDown
  have hBridge10 : (q11EdgeS002G033082F00AtanDown ^ 2) = N3.frac (1426505915313634430025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5907012426276759058036223948594595023422966036522690326941244475080638738223672218584237988332871103515625 : Int) * (1426505915313634430025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F00AtanP5 * (q11EdgeS002G033082F00AtanDown ^ 2)) = N3.frac (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F00AtanP5 * (q11EdgeS002G033082F00AtanDown ^ 2)) = q11EdgeS002G033082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F00AtanDown ^ 2) 5 q11EdgeS002G033082F00AtanP5 q11EdgeS002G033082F00AtanP6 q11EdgeS002G033082F00AtanP5_exact hBridge19
def q11EdgeS002G033082F00AtanSeries : QI := ⟨((28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Rat) / (1001 * 2 ^ 507)), ((28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G033082F00AtanShifted : QI := ⟨((28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Rat) / (1001 * 2 ^ 507)), ((28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G033082F00AtanPositive : QI := ⟨((60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G033082F00AtanValue : QI := ⟨((825844554427 : Rat) / 549755813888), ((206461138607 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f9642ef18a59c868 : q11EdgeS002G033082F00AtanSeries.lo = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_334c51d4ae60bac0 : q11EdgeS002G033082F00AtanSeries.hi = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanSeries_exact : atser q11EdgeS002G033082F00AtanRatio = q11EdgeS002G033082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082F00AtanRatio q11EdgeS002G033082F00AtanDown q11EdgeS002G033082F00AtanUp q11EdgeS002G033082F00AtanH0 q11EdgeS002G033082F00AtanP6 q11EdgeS002G033082F00AtanSeries
    q11EdgeS002G033082F00AtanDown_exact q11EdgeS002G033082F00AtanUp_exact q11EdgeS002G033082F00AtanH0_exact q11EdgeS002G033082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F00AtanDown = N3.frac (37769113245) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082F00AtanUp = N3.frac (75538226491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082F00AtanH0 = N3.frac (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7243e6732664bc33
  have hBridge7 : q11EdgeS002G033082F00AtanP6 = N3.frac (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_78ff3b06673faac7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37769113245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37769113245 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (37769113245 : Int) * (193868455467446414353021159681237791064121896370389712027040387422044395180369932974038047849303149101448386185746394273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (7322239649183223034668449587881898232474468960497403498332226894731868370984924199489502674159059332747724091371949170147356445885 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanH0) = N3.frac (7322239649183223034668449587881898232474468960497403498332226894731868370984924199489502674159059332747724091371949170147356445885) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37769113245 : Int) * (8426388167914940698784405407006292731863145307910687260454696414833399374660301459407305033362636312017348985944790820556640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (318257208960307470779847641657210986617359554976369141485892239083938158789857109226193274385331914020332408254834717819440233702392578125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanP6) = N3.frac (318257208960307470779847641657210986617359554976369141485892239083938158789857109226193274385331914020332408254834717819440233702392578125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (318257208960307470779847641657210986617359554976369141485892239083938158789857109226193274385331914020332408254834717819440233702392578125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (318257208960307470779847641657210986617359554976369141485892239083938158789857109226193274385331914020332408254834717819440233702392578125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanP6) / (13 : Rat)) = N3.frac (318257208960307470779847641657210986617359554976369141485892239083938158789857109226193274385331914020332408254834717819440233702392578125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7322239649183223034668449587881898232474468960497403498332226894731868370984924199489502674159059332747724091371949170147356445885 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (318257208960307470779847641657210986617359554976369141485892239083938158789857109226193274385331914020332408254834717819440233702392578125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanH0) - ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanP6) / (13 : Rat))) = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7322239649183223034668449587881898232474468960497403498332226894731868370984924199489502674159059332747724091371949170147356445885 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (318257208960307470779847641657210986617359554976369141485892239083938158789857109226193274385331914020332408254834717819440233702392578125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (28769144850236603283484860759631219302486354778526299742727585997460233941895780338766142195627666738055530913962625388144886131649825077883266796416194345 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanH0) + ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanP6) / (13 : Rat))) = N3.frac (28769144850236603283484860759631219302486354778526299742727585997460233941895780338766142195627666738055530913962625388144886131649825077883266796416194345) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75538226491 : Int) * 549755813888 - (37769113245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G033082F00AtanUp - q11EdgeS002G033082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((28769144850236603283484860759631219302486354778526299742727585997460233941895780338766142195627666738055530913962625388144886131649825077883266796416194345 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanH0) + ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F00AtanUp - q11EdgeS002G033082F00AtanDown)) = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082F00AtanSeries.lo = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9642ef18a59c868
  have hBridge52 : q11EdgeS002G033082F00AtanSeries.hi = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_334c51d4ae60bac0
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanH0) - ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanP6) / (13 : Rat))) = q11EdgeS002G033082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanH0) + ((q11EdgeS002G033082F00AtanDown * q11EdgeS002G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F00AtanUp - q11EdgeS002G033082F00AtanDown)) = q11EdgeS002G033082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_47a49a632356a42a : q11EdgeS002G033082F00AtanShifted.lo = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b9edffbd19d301c : q11EdgeS002G033082F00AtanShifted.hi = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanShifted_exact : atanS q11EdgeS002G033082F00AtanReduced = q11EdgeS002G033082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082F00AtanReduced q11EdgeS002G033082F00AtanRatio q11EdgeS002G033082F00AtanIndex q11EdgeS002G033082F00AtanSeries q11EdgeS002G033082F00AtanShifted
    q11EdgeS002G033082F00AtanIndex_exact q11EdgeS002G033082F00AtanRatio_exact q11EdgeS002G033082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F00AtanSeries.lo = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9642ef18a59c868
  have hBridge5 : q11EdgeS002G033082F00AtanSeries.hi = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_334c51d4ae60bac0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082F00AtanSeries.lo) = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082F00AtanSeries.hi) = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082F00AtanShifted.lo = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47a49a632356a42a
  have hBridge17 : q11EdgeS002G033082F00AtanShifted.hi = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b9edffbd19d301c
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082F00AtanSeries.lo) = q11EdgeS002G033082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082F00AtanSeries.hi) = q11EdgeS002G033082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90eebf3fc6249f4f : q11EdgeS002G033082F00AtanPositive.lo = N3.frac (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2cc4b1e0749f194 : q11EdgeS002G033082F00AtanPositive.hi = N3.frac (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F00AtanPositive_exact : atanP q11EdgeS002G033082F00AtanMagnitude = q11EdgeS002G033082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082F00AtanMagnitude q11EdgeS002G033082F00AtanReduced q11EdgeS002G033082F00AtanShifted q11EdgeS002G033082F00AtanPositive
    q11EdgeS002G033082F00AtanReduced_exact q11EdgeS002G033082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F00AtanMagnitude = N3.frac (2642190423283781) (181522753906250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (181522753906250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181522753906249 rfl
  have hInt7 : (1 : Int) * 181522753906250 < (2642190423283781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2460667669377530 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082F00AtanShifted.lo = N3.frac (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47a49a632356a42a
  have hBridge24 : q11EdgeS002G033082F00AtanShifted.hi = N3.frac (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b9edffbd19d301c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (28769144850618057177389439400208975506956930885954808866361330641260284737377347368863625763222933633705745203895607170133720119628138484091148580301887273 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F00AtanShifted.hi) = N3.frac (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (28769144850236554271874680872280719205949539568034360669356119636612445114490961412289688557632845904291275572847866256954014887103280884087276627959163095 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F00AtanShifted.lo) = N3.frac (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082F00AtanPositive.lo = N3.frac (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90eebf3fc6249f4f
  have hBridge46 : q11EdgeS002G033082F00AtanPositive.hi = N3.frac (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2cc4b1e0749f194
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F00AtanShifted.hi) = q11EdgeS002G033082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F00AtanShifted.lo) = q11EdgeS002G033082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082F00AtanValue_exact : atanI q11EdgeS002G033082F00AtanArgument = q11EdgeS002G033082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082F00AtanArgument q11EdgeS002G033082F00AtanMagnitude q11EdgeS002G033082F00AtanPositive q11EdgeS002G033082F00AtanValue
    q11EdgeS002G033082F00AtanMagnitude_exact q11EdgeS002G033082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F00AtanArgument = N3.frac (2642190423283781) (181522753906250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (181522753906250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181522753906249 rfl
  have hInt7 : (0 : Int) * 181522753906250 ≤ (2642190423283781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2642190423283781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F00AtanPositive.lo = N3.frac (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90eebf3fc6249f4f
  have hBridge10 : q11EdgeS002G033082F00AtanPositive.hi = N3.frac (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2cc4b1e0749f194
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1651689108854 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12220374775733596190249899822553200936017199245048721987170576289173452753935882944479545120522178658337451855500510311568657678493304648934121779082931749133473697234944 rfl
  have hInt13 : (60085605820871191019233862708745121695320578918382643795246763227853217960303491981803369423995174400300317982783740654392403476302233484770438177361047959261281113639719 : Int) * 1099511627776 < ((1651689108854 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27777965049755149071996229163340680306278439037289020374557630003114510261214009992997912916809731269739178647571848466266138144290280293038312987969868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G033082F00AtanPositive.lo) = N3.frac (1651689108854) 1099511627776 := root129_rdn_cert (1651689108854 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1651689108856 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12225514235442393395397389135472201947871937360579144600594036911380447343464587186478988840630789924480131235293166370224284978520814856541045313687303023354471207927807 rfl
  have hInt17 : (60085605820907573971696232960111817159322486378146750671417997412597563496499338705229334195353547893137736327567085700666288180686497256199043914625326389838147682006233 : Int) * 1099511627776 ≤ (1651689108856 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27772825590046351866848739850421679294423700921758597761134169380907515671685305750998469196701120003596499267779192407610510844262770085431389453365496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G033082F00AtanPositive.hi) = N3.frac (1651689108856) 1099511627776 := root129_rup_cert (1651689108856 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082F00AtanValue.lo = N3.frac (825844554427) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G033082F00AtanValue.hi = N3.frac (206461138607) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651689108854 : Int) * 549755813888 = (825844554427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082F00AtanPositive.lo) = q11EdgeS002G033082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651689108856 : Int) * 137438953472 = (206461138607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082F00AtanPositive.hi) = q11EdgeS002G033082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082F00 : EV := ⟨⟨((526316389185 : Rat) / 1099511627776), ((526316389189 : Rat) / 1099511627776)⟩, ⟨((2336677742253 : Rat) / 2199023255552), ((2336677742255 : Rat) / 2199023255552)⟩, ⟨((825844554427 : Rat) / 549755813888), ((206461138607 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G033082F00AtU_exact : edge q11EdgeS002G033082F00U q11EdgeS002G033082Y = q11EdgeS002G033082F00 := by
  refine q11Edge082_exact q11EdgeS002G033082F00U q11EdgeS002G033082Y q11EdgeS002G033082F00LogArgument q11EdgeS002G033082F00AtanArgument q11EdgeS002G033082F00LogValue q11EdgeS002G033082F00AtanValue q11EdgeS002G033082F00
    q11EdgeS002G033082F00LogArgument_exact q11EdgeS002G033082F00AtanArgument_exact q11EdgeS002G033082F00LogValue_exact q11EdgeS002G033082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F00U = N3.frac (55485998888959401) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (55485998888959401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55485998888959401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082F00LogValue.lo = N3.frac (2336677742253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G033082F00LogValue.hi = N3.frac (2336677742255) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2336677742253 : Int) * (2199023255552 : Int) = (2336677742253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.lo) = N3.frac (2336677742253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2336677742255 : Int) * (2199023255552 : Int) = (2336677742255 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.hi) = N3.frac (2336677742255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082F00AtanValue.lo = N3.frac (825844554427) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G033082F00AtanValue.hi = N3.frac (206461138607) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2336677742253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (137654486701 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.lo) - (1 : Rat)) = N3.frac (137654486701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55485998888959401 : Int) * (137654486701 : Int) * (42262509577913541842698240000 : Int) = (7637896696151962640683426101 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.lo) - (1 : Rat))) = N3.frac (7637896696151962640683426101) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (825844554427 : Int) * (8452501915582708368539648 : Int) = (2518480907343559283671875 : Int) * 15375011417896 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.lo) = N3.frac (2518480907343559283671875) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7637896696151962640683426101 : Int) * 8452501915582708368539648 + (2518480907343559283671875 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (20230301232869759059042801101 : Int) * 42262509577913541842698240000 * 8452501915582708368539648 := rfl
  have hBridge57 : ((q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.lo)) = N3.frac (20230301232869759059042801101) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2336677742255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (137654486703 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.hi) - (1 : Rat)) = N3.frac (137654486703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55485998888959401 : Int) * (137654486703 : Int) * (42262509577913541842698240000 : Int) = (7637896696262934638461344903 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.hi) - (1 : Rat))) = N3.frac (7637896696262934638461344903) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2113125478895677092134912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (206461138607 : Int) * (2113125478895677092134912 : Int) = (629620226836652216484375 : Int) * 15375011417896 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.hi) = N3.frac (629620226836652216484375) (2113125478895677092134912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2113125478895677092134912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3250962275224118603284480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7637896696262934638461344903 : Int) * 2113125478895677092134912 + (629620226836652216484375 : Int) * 42262509577913541842698240000) * (3250962275224118603284480000 : Int) = (1556177017922767612934526531 : Int) * 42262509577913541842698240000 * 2113125478895677092134912 := rfl
  have hBridge77 : ((q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.hi)) = N3.frac (1556177017922767612934526531) (3250962275224118603284480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (526316389185 : Int) * 42262509577913541842698240000 ≤ (20230301232869759059042801101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7514650049723396660580581376 rfl
  have hInt80 : (20230301232869759059042801101 : Int) * 1099511627776 < ((526316389185 : Int)+1) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34747859528190145182117658623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.lo))) = N3.frac (526316389185) 1099511627776 := root129_rdn_cert (526316389185 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3250962275224118603284480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((526316389189 : Int)-1) * 3250962275224118603284480000 < (1556177017922767612934526531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500567618069827451466285055 rfl
  have hInt84 : (1556177017922767612934526531 : Int) * 1099511627776 ≤ (526316389189 : Int) * 3250962275224118603284480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1750394657154291151818194944 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.hi))) = N3.frac (526316389189) 1099511627776 := root129_rup_cert (526316389189 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082F00.g.lo = N3.frac (526316389185) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (526316389185 : Int) * 1099511627776 = (526316389185 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.lo))) = q11EdgeS002G033082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082F00.g.hi = N3.frac (526316389189) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (526316389189 : Int) * 1099511627776 = (526316389189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F00AtanValue.hi))) = q11EdgeS002G033082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082F00.l.lo = N3.frac (2336677742253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2336677742253 : Int) * 2199023255552 = (2336677742253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.lo) = q11EdgeS002G033082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082F00.l.hi = N3.frac (2336677742255) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2336677742255 : Int) * 2199023255552 = (2336677742255 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F00LogValue.hi) = q11EdgeS002G033082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082F00.a.lo = N3.frac (825844554427) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (825844554427 : Int) * 549755813888 = (825844554427 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G033082F00AtanValue.lo = q11EdgeS002G033082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082F00.a.hi = N3.frac (206461138607) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (206461138607 : Int) * 137438953472 = (206461138607 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G033082F00AtanValue.hi = q11EdgeS002G033082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082F00_exact : edge (q11EdgeS002G033082X + frequencyEdge 0) q11EdgeS002G033082Y = q11EdgeS002G033082F00 := by
  rw [q11EdgeS002G033082F00U_exact]
  exact q11EdgeS002G033082F00AtU_exact

end Li2Lean.P0.Q11Data
end
