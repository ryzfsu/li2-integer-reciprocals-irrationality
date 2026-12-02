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
def q11EdgeS002G033082F04U : Rat := ((132361055978439401 : Rat) / 19218764272370000)
def q11EdgeS002G033082F04LogArgument : Rat := ((17533980314719466366038272405801301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082F04AtanArgument : Rat := ((132361055978439401 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082F04U_exact : q11EdgeS002G033082X + frequencyEdge 4 = q11EdgeS002G033082F04U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 2 + (9 : Int) * 19218764272370000) * (19218764272370000 : Int) = (132361055978439401 : Int) * 19218764272370000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G033082X + frequencyEdge 4) = N3.frac (132361055978439401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082F04U = N3.frac (132361055978439401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132361055978439401 : Int) * 19218764272370000 = (132361055978439401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X + frequencyEdge 4) = q11EdgeS002G033082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082F04LogArgument_exact : q11EdgeS002G033082F04U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082F04LogArgument := by
  have hBridge1 : q11EdgeS002G033082F04U = N3.frac (132361055978439401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132361055978439401 : Int) * (132361055978439401 : Int) * (369360900156925575545416900000000 : Int) = (17519449139727568697199771429238801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082F04U * q11EdgeS002G033082F04U) = N3.frac (17519449139727568697199771429238801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04U ^ 2) = (q11EdgeS002G033082F04U * q11EdgeS002G033082F04U) := pow_two q11EdgeS002G033082F04U
  have hBridge8 : (q11EdgeS002G033082F04U ^ 2) = N3.frac (17519449139727568697199771429238801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((17519449139727568697199771429238801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (17533980314719466366038272405801301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082F04U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (17533980314719466366038272405801301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082F04LogArgument = N3.frac (17533980314719466366038272405801301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17533980314719466366038272405801301 : Int) * 369360900156925575545416900000000 = (17533980314719466366038272405801301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082F04U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082F04AtanArgument_exact : q11EdgeS002G033082F04U / q11EdgeS002G033082Y = q11EdgeS002G033082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G033082F04U = N3.frac (132361055978439401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (132361055978439401 : Int) * 15375011417896 * (3811977832031250 : Int) = (132361055978439401 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082F04U / q11EdgeS002G033082Y) = N3.frac (132361055978439401) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082F04AtanArgument = N3.frac (132361055978439401) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132361055978439401 : Int) * 3811977832031250 = (132361055978439401 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082F04U / q11EdgeS002G033082Y) = q11EdgeS002G033082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082F04LogK : Int := 6
def q11EdgeS002G033082F04LogDown : Rat := ((815547850229 : Rat) / 1099511627776)
def q11EdgeS002G033082F04LogUp : Rat := ((407773925115 : Rat) / 549755813888)
def q11EdgeS002G033082F04LogY : Rat := ((-283963777547 : Rat) / 1915059478005)
theorem q11EdgeS002G033082F04LogK_exact : logRed q11EdgeS002G033082F04LogArgument = q11EdgeS002G033082F04LogK := by
  have hBridge1 : q11EdgeS002G033082F04LogArgument = N3.frac (17533980314719466366038272405801301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-97295879045313445705489221111299 : Int) * 17533980314719466366038272405801301 + (4618745587741022056835664166055442 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082F04LogArgument.num = (17533980314719466366038272405801301 : Int) ∧ q11EdgeS002G033082F04LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-97295879045313445705489221111299) (4618745587741022056835664166055442) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 113 ≤ 17533980314719466366038272405801301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17533980314719466366038272405801301 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17533980314719466366038272405801301 = 113 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11819548805021618417453340800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17533980314719466366038272405801301 : Int) * 1 * (11819548805021618417453340800000000 : Int) = (17533980314719466366038272405801301 : Int) * 369360900156925575545416900000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082F04LogArgument / pow2z (5 : Int)) = N3.frac (17533980314719466366038272405801301) (11819548805021618417453340800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (11819548805021618417453340800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11819548805021618417453340799999999 rfl
  have hInt41 : (4 : Int) * 11819548805021618417453340800000000 < (17533980314719466366038272405801301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323745724071925428301454017403902 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G033082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (113 : Int) - 108 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G033082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17533980314719466366038272405801301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G033082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G033082F04LogDown_exact : rdn (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK) = q11EdgeS002G033082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogArgument = N3.frac (17533980314719466366038272405801301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23639097610043236834906681600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17533980314719466366038272405801301 : Int) * 1 * (23639097610043236834906681600000000 : Int) = (17533980314719466366038272405801301 : Int) * 369360900156925575545416900000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK) = N3.frac (17533980314719466366038272405801301) (23639097610043236834906681600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23639097610043236834906681600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815547850229 : Int) * 23639097610043236834906681600000000 ≤ (17533980314719466366038272405801301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5287676467973972509302001728536576 rfl
  have hInt18 : (17533980314719466366038272405801301 : Int) * 1099511627776 < ((815547850229 : Int)+1) * 23639097610043236834906681600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18351421142069264325604679871463423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK)) = N3.frac (815547850229) 1099511627776 := root129_rdn_cert (815547850229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F04LogDown = N3.frac (815547850229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815547850229 : Int) * 1099511627776 = (815547850229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK)) = q11EdgeS002G033082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F04LogUp_exact : rup (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK) = q11EdgeS002G033082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogArgument = N3.frac (17533980314719466366038272405801301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23639097610043236834906681600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17533980314719466366038272405801301 : Int) * 1 * (23639097610043236834906681600000000 : Int) = (17533980314719466366038272405801301 : Int) * 369360900156925575545416900000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK) = N3.frac (17533980314719466366038272405801301) (23639097610043236834906681600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (23639097610043236834906681600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815547850230 : Int)-1) * 23639097610043236834906681600000000 < (17533980314719466366038272405801301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5287676467973972509302001728536575 rfl
  have hInt18 : (17533980314719466366038272405801301 : Int) * 1099511627776 ≤ (815547850230 : Int) * 23639097610043236834906681600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18351421142069264325604679871463424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK)) = N3.frac (815547850230) 1099511627776 := root129_rup_cert (815547850230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F04LogUp = N3.frac (407773925115) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815547850230 : Int) * 549755813888 = (407773925115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082F04LogArgument / pow2z q11EdgeS002G033082F04LogK)) = q11EdgeS002G033082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F04LogY_exact : logCoordinate q11EdgeS002G033082F04LogDown = q11EdgeS002G033082F04LogY := by
  have hBridge1 : q11EdgeS002G033082F04LogDown = N3.frac (815547850229) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815547850229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283963777547 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082F04LogDown - (1 : Rat)) = N3.frac (-283963777547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815547850229 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915059478005 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082F04LogDown + (1 : Rat)) = N3.frac (1915059478005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283963777547 : Int) * 1099511627776 * (1915059478005 : Int) = (-283963777547 : Int) * 1099511627776 * (1915059478005 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082F04LogDown - (1 : Rat)) / (q11EdgeS002G033082F04LogDown + (1 : Rat))) = N3.frac (-283963777547) (1915059478005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082F04LogDown = ((q11EdgeS002G033082F04LogDown - (1 : Rat)) / (q11EdgeS002G033082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082F04LogDown = N3.frac (-283963777547) (1915059478005) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt23 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283963777547 : Int) * 1915059478005 = (-283963777547 : Int) * 1915059478005 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082F04LogDown = q11EdgeS002G033082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082F04LogH0 : Rat := ((51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668 : Rat) / 51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125)
def q11EdgeS002G033082F04LogH1 : Rat := ((4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127 : Rat) / 13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125)
def q11EdgeS002G033082F04LogH2 : Rat := ((771789247921197892964732612118227865687426225712565501833233242508958172128 : Rat) / 3798256819741969921470432879328526301129675820979477277044948076508863703125)
def q11EdgeS002G033082F04LogH3 : Rat := ((150527930843738996120151465496678281590359902226567 : Rat) / 1035666175524314047944321735238236990459060103048125)
def q11EdgeS002G033082F04LogH4 : Rat := ((4563077743321496975401684 : Rat) / 40341980847264613866580275)
def q11EdgeS002G033082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F04LogP1 : Rat := ((80635426958762101337209 : Rat) / 3667452804296783078780025)
def q11EdgeS002G033082F04LogP2 : Rat := ((6502072080821857867186801692608619745927909681 : Rat) / 13450210071744338284991191366730350525442339000625)
def q11EdgeS002G033082F04LogP3 : Rat := ((524297358353717230486822655830271924296899412695748042198404276620329 : Rat) / 49328010645999609369745881549721120793891893778954250351233091902712515625)
def q11EdgeS002G033082F04LogP4 : Rat := ((42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761 : Rat) / 180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625)
def q11EdgeS002G033082F04LogP5 : Rat := ((3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049 : Rat) / 663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625)
def q11EdgeS002G033082F04LogP6 : Rat := ((274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241 : Rat) / 2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625)
theorem q11EdgeS002G033082F04LogH6_exact : hsum (q11EdgeS002G033082F04LogY ^ 2) 6 0 = q11EdgeS002G033082F04LogH6 := by
  have hBridge1 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt2 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge6 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge8 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082F04LogH5_exact : hsum (q11EdgeS002G033082F04LogY ^ 2) 5 1 = q11EdgeS002G033082F04LogH5 := by
  have hBridge1 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt2 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge6 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge8 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80635426958762101337209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3667452804296783078780025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH6)) = q11EdgeS002G033082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 5 0 q11EdgeS002G033082F04LogH6 q11EdgeS002G033082F04LogH5 q11EdgeS002G033082F04LogH6_exact hBridge32
theorem q11EdgeS002G033082F04LogH4_exact : hsum (q11EdgeS002G033082F04LogY ^ 2) 4 2 = q11EdgeS002G033082F04LogH4 := by
  have hBridge1 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt2 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge6 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge8 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogH4 = N3.frac (4563077743321496975401684) (40341980847264613866580275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40341980847264613866580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80635426958762101337209 : Int) * (1 : Int) * (40341980847264613866580275 : Int) = (80635426958762101337209 : Int) * 3667452804296783078780025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH5) = N3.frac (80635426958762101337209) (40341980847264613866580275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40341980847264613866580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40341980847264613866580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40341980847264613866580275 + (80635426958762101337209 : Int) * 9) * (40341980847264613866580275 : Int) = (4563077743321496975401684 : Int) * 9 * 40341980847264613866580275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH5)) = N3.frac (4563077743321496975401684) (40341980847264613866580275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40341980847264613866580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40341980847264613866580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4563077743321496975401684 : Int) * 40341980847264613866580275 = (4563077743321496975401684 : Int) * 40341980847264613866580275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH5)) = q11EdgeS002G033082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 4 1 q11EdgeS002G033082F04LogH5 q11EdgeS002G033082F04LogH4 q11EdgeS002G033082F04LogH5_exact hBridge32
theorem q11EdgeS002G033082F04LogH3_exact : hsum (q11EdgeS002G033082F04LogY ^ 2) 3 3 = q11EdgeS002G033082F04LogH3 := by
  have hBridge1 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt2 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge6 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge8 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogH3 = N3.frac (150527930843738996120151465496678281590359902226567) (1035666175524314047944321735238236990459060103048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F04LogH4 = N3.frac (4563077743321496975401684) (40341980847264613866580275) := rfl
  have hInt19 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40341980847264613866580275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147952310789187721134903105034033855779865729006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80635426958762101337209 : Int) * (4563077743321496975401684 : Int) * (147952310789187721134903105034033855779865729006875 : Int) = (367945722078753569321194351806346544356310459956 : Int) * 3667452804296783078780025 * 40341980847264613866580275 := rfl
  have hBridge23 : ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH4) = N3.frac (367945722078753569321194351806346544356310459956) (147952310789187721134903105034033855779865729006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147952310789187721134903105034033855779865729006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1035666175524314047944321735238236990459060103048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147952310789187721134903105034033855779865729006875 + (367945722078753569321194351806346544356310459956 : Int) * 7) * (1035666175524314047944321735238236990459060103048125 : Int) = (150527930843738996120151465496678281590359902226567 : Int) * 7 * 147952310789187721134903105034033855779865729006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH4)) = N3.frac (150527930843738996120151465496678281590359902226567) (1035666175524314047944321735238236990459060103048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1035666175524314047944321735238236990459060103048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1035666175524314047944321735238236990459060103048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150527930843738996120151465496678281590359902226567 : Int) * 1035666175524314047944321735238236990459060103048125 = (150527930843738996120151465496678281590359902226567 : Int) * 1035666175524314047944321735238236990459060103048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH4)) = q11EdgeS002G033082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 3 2 q11EdgeS002G033082F04LogH4 q11EdgeS002G033082F04LogH3 q11EdgeS002G033082F04LogH4_exact hBridge32
theorem q11EdgeS002G033082F04LogH2_exact : hsum (q11EdgeS002G033082F04LogY ^ 2) 2 4 = q11EdgeS002G033082F04LogH2 := by
  have hBridge1 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt2 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge6 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge8 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogH2 = N3.frac (771789247921197892964732612118227865687426225712565501833233242508958172128) (3798256819741969921470432879328526301129675820979477277044948076508863703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F04LogH3 = N3.frac (150527930843738996120151465496678281590359902226567) (1035666175524314047944321735238236990459060103048125) := rfl
  have hInt19 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1035666175524314047944321735238236990459060103048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80635426958762101337209 : Int) * (150527930843738996120151465496678281590359902226567 : Int) * (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) = (12137883972803908670646036252522605461491061516670046424243627207185431503 : Int) * 3667452804296783078780025 * 1035666175524314047944321735238236990459060103048125 := rfl
  have hBridge23 : ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH3) = N3.frac (12137883972803908670646036252522605461491061516670046424243627207185431503) (3798256819741969921470432879328526301129675820979477277044948076508863703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3798256819741969921470432879328526301129675820979477277044948076508863703125 + (12137883972803908670646036252522605461491061516670046424243627207185431503 : Int) * 5) * (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) = (771789247921197892964732612118227865687426225712565501833233242508958172128 : Int) * 5 * 3798256819741969921470432879328526301129675820979477277044948076508863703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH3)) = N3.frac (771789247921197892964732612118227865687426225712565501833233242508958172128) (3798256819741969921470432879328526301129675820979477277044948076508863703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (771789247921197892964732612118227865687426225712565501833233242508958172128 : Int) * 3798256819741969921470432879328526301129675820979477277044948076508863703125 = (771789247921197892964732612118227865687426225712565501833233242508958172128 : Int) * 3798256819741969921470432879328526301129675820979477277044948076508863703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH3)) = q11EdgeS002G033082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 2 3 q11EdgeS002G033082F04LogH3 q11EdgeS002G033082F04LogH2 q11EdgeS002G033082F04LogH3_exact hBridge32
theorem q11EdgeS002G033082F04LogH1_exact : hsum (q11EdgeS002G033082F04LogY ^ 2) 1 5 = q11EdgeS002G033082F04LogH1 := by
  have hBridge1 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt2 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge6 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge8 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogH1 = N3.frac (4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127) (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F04LogH2 = N3.frac (771789247921197892964732612118227865687426225712565501833233242508958172128) (3798256819741969921470432879328526301129675820979477277044948076508863703125) := rfl
  have hInt19 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3798256819741969921470432879328526301129675820979477277044948076508863703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80635426958762101337209 : Int) * (771789247921197892964732612118227865687426225712565501833233242508958172128 : Int) * (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) = (62233555528307687655905471952145444701211124856902950600497376251129706544336603431764197193110752 : Int) * 3667452804296783078780025 * 3798256819741969921470432879328526301129675820979477277044948076508863703125 := rfl
  have hBridge23 : ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH2) = N3.frac (62233555528307687655905471952145444701211124856902950600497376251129706544336603431764197193110752) (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 + (62233555528307687655905471952145444701211124856902950600497376251129706544336603431764197193110752 : Int) * 3) * (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) = (4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127 : Int) * 3 * 13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH2)) = N3.frac (4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127) (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127 : Int) * 13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 = (4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127 : Int) * 13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH2)) = q11EdgeS002G033082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 1 4 q11EdgeS002G033082F04LogH2 q11EdgeS002G033082F04LogH1 q11EdgeS002G033082F04LogH2_exact hBridge32
theorem q11EdgeS002G033082F04LogH0_exact : hsum (q11EdgeS002G033082F04LogY ^ 2) 0 6 = q11EdgeS002G033082F04LogH0 := by
  have hBridge1 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt2 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge6 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge8 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F04LogH0 = N3.frac (51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668) (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F04LogH1 = N3.frac (4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127) (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125) := rfl
  have hInt19 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80635426958762101337209 : Int) * (4705542763862330520302787852380092399427969449128116204428471136450734345345360103423344906786470127 : Int) * (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) = (379433449836752495070163201725470514473234501208360743850184316917438520130238296450538176122964300120447072008815632055543 : Int) * 3667452804296783078780025 * 13929927625002068497940647141283840864180274972813639761483921280598813916403070499974742128780078125 := rfl
  have hBridge23 : ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH1) = N3.frac (379433449836752495070163201725470514473234501208360743850184316917438520130238296450538176122964300120447072008815632055543) (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 + (379433449836752495070163201725470514473234501208360743850184316917438520130238296450538176122964300120447072008815632055543 : Int) * 1) * (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) = (51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668 : Int) * 1 * 51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH1)) = N3.frac (51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668) (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668 : Int) * 51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 = (51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668 : Int) * 51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F04LogY ^ 2) * q11EdgeS002G033082F04LogH1)) = q11EdgeS002G033082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 0 5 q11EdgeS002G033082F04LogH1 q11EdgeS002G033082F04LogH0 q11EdgeS002G033082F04LogH1_exact hBridge32
theorem q11EdgeS002G033082F04LogP0_exact : (q11EdgeS002G033082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F04LogP0 := by
  have hBridge1 : q11EdgeS002G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082F04LogP1_exact : (q11EdgeS002G033082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F04LogP1 := by
  have hBridge1 : q11EdgeS002G033082F04LogP1 = N3.frac (80635426958762101337209) (3667452804296783078780025) := rfl
  have hBridge2 : q11EdgeS002G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt4 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge8 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge10 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80635426958762101337209 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1 * 3667452804296783078780025 := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogP0 * (q11EdgeS002G033082F04LogY ^ 2)) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80635426958762101337209 : Int) * 3667452804296783078780025 = (80635426958762101337209 : Int) * 3667452804296783078780025 := rfl
  have hBridge19 : (q11EdgeS002G033082F04LogP0 * (q11EdgeS002G033082F04LogY ^ 2)) = q11EdgeS002G033082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 0 q11EdgeS002G033082F04LogP0 q11EdgeS002G033082F04LogP1 q11EdgeS002G033082F04LogP0_exact hBridge19
theorem q11EdgeS002G033082F04LogP2_exact : (q11EdgeS002G033082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F04LogP2 := by
  have hBridge1 : q11EdgeS002G033082F04LogP2 = N3.frac (6502072080821857867186801692608619745927909681) (13450210071744338284991191366730350525442339000625) := rfl
  have hBridge2 : q11EdgeS002G033082F04LogP1 = N3.frac (80635426958762101337209) (3667452804296783078780025) := rfl
  have hBridge3 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt4 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge8 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge10 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge9.trans hBridge8
  have hInt11 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13450210071744338284991191366730350525442339000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80635426958762101337209 : Int) * (80635426958762101337209 : Int) * (13450210071744338284991191366730350525442339000625 : Int) = (6502072080821857867186801692608619745927909681 : Int) * 3667452804296783078780025 * 3667452804296783078780025 := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogP1 * (q11EdgeS002G033082F04LogY ^ 2)) = N3.frac (6502072080821857867186801692608619745927909681) (13450210071744338284991191366730350525442339000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13450210071744338284991191366730350525442339000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13450210071744338284991191366730350525442339000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6502072080821857867186801692608619745927909681 : Int) * 13450210071744338284991191366730350525442339000625 = (6502072080821857867186801692608619745927909681 : Int) * 13450210071744338284991191366730350525442339000625 := rfl
  have hBridge19 : (q11EdgeS002G033082F04LogP1 * (q11EdgeS002G033082F04LogY ^ 2)) = q11EdgeS002G033082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 1 q11EdgeS002G033082F04LogP1 q11EdgeS002G033082F04LogP2 q11EdgeS002G033082F04LogP1_exact hBridge19
theorem q11EdgeS002G033082F04LogP3_exact : (q11EdgeS002G033082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F04LogP3 := by
  have hBridge1 : q11EdgeS002G033082F04LogP3 = N3.frac (524297358353717230486822655830271924296899412695748042198404276620329) (49328010645999609369745881549721120793891893778954250351233091902712515625) := rfl
  have hBridge2 : q11EdgeS002G033082F04LogP2 = N3.frac (6502072080821857867186801692608619745927909681) (13450210071744338284991191366730350525442339000625) := rfl
  have hBridge3 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt4 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge8 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge10 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge9.trans hBridge8
  have hInt11 : (13450210071744338284991191366730350525442339000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49328010645999609369745881549721120793891893778954250351233091902712515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6502072080821857867186801692608619745927909681 : Int) * (80635426958762101337209 : Int) * (49328010645999609369745881549721120793891893778954250351233091902712515625 : Int) = (524297358353717230486822655830271924296899412695748042198404276620329 : Int) * 13450210071744338284991191366730350525442339000625 * 3667452804296783078780025 := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogP2 * (q11EdgeS002G033082F04LogY ^ 2)) = N3.frac (524297358353717230486822655830271924296899412695748042198404276620329) (49328010645999609369745881549721120793891893778954250351233091902712515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49328010645999609369745881549721120793891893778954250351233091902712515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49328010645999609369745881549721120793891893778954250351233091902712515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524297358353717230486822655830271924296899412695748042198404276620329 : Int) * 49328010645999609369745881549721120793891893778954250351233091902712515625 = (524297358353717230486822655830271924296899412695748042198404276620329 : Int) * 49328010645999609369745881549721120793891893778954250351233091902712515625 := rfl
  have hBridge19 : (q11EdgeS002G033082F04LogP2 * (q11EdgeS002G033082F04LogY ^ 2)) = q11EdgeS002G033082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 2 q11EdgeS002G033082F04LogP2 q11EdgeS002G033082F04LogP3 q11EdgeS002G033082F04LogP2_exact hBridge19
theorem q11EdgeS002G033082F04LogP4_exact : (q11EdgeS002G033082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F04LogP4 := by
  have hBridge1 : q11EdgeS002G033082F04LogP4 = N3.frac (42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761) (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625) := rfl
  have hBridge2 : q11EdgeS002G033082F04LogP3 = N3.frac (524297358353717230486822655830271924296899412695748042198404276620329) (49328010645999609369745881549721120793891893778954250351233091902712515625) := rfl
  have hBridge3 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt4 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge8 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge10 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge9.trans hBridge8
  have hInt11 : (49328010645999609369745881549721120793891893778954250351233091902712515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (524297358353717230486822655830271924296899412695748042198404276620329 : Int) * (80635426958762101337209 : Int) * (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 : Int) = (42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761 : Int) * 49328010645999609369745881549721120793891893778954250351233091902712515625 * 3667452804296783078780025 := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogP3 * (q11EdgeS002G033082F04LogY ^ 2)) = N3.frac (42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761) (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761 : Int) * 180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 = (42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761 : Int) * 180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 := rfl
  have hBridge19 : (q11EdgeS002G033082F04LogP3 * (q11EdgeS002G033082F04LogY ^ 2)) = q11EdgeS002G033082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 3 q11EdgeS002G033082F04LogP3 q11EdgeS002G033082F04LogP4 q11EdgeS002G033082F04LogP3_exact hBridge19
theorem q11EdgeS002G033082F04LogP5_exact : (q11EdgeS002G033082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F04LogP5 := by
  have hBridge1 : q11EdgeS002G033082F04LogP5 = N3.frac (3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049) (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625) := rfl
  have hBridge2 : q11EdgeS002G033082F04LogP4 = N3.frac (42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761) (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625) := rfl
  have hBridge3 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt4 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge8 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge10 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge9.trans hBridge8
  have hInt11 : (180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42276941344203084584602753213871336204982625111949845793408926126001313836727519066093521761 : Int) * (80635426958762101337209 : Int) * (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 : Int) = (3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049 : Int) * 180908150974052837635592820016673257976367207439138178720570406241543037875364551947723923750390625 * 3667452804296783078780025 := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogP4 * (q11EdgeS002G033082F04LogY ^ 2)) = N3.frac (3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049) (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049 : Int) * 663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 = (3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049 : Int) * 663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 := rfl
  have hBridge19 : (q11EdgeS002G033082F04LogP4 * (q11EdgeS002G033082F04LogY ^ 2)) = q11EdgeS002G033082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 4 q11EdgeS002G033082F04LogP4 q11EdgeS002G033082F04LogP5 q11EdgeS002G033082F04LogP4_exact hBridge19
theorem q11EdgeS002G033082F04LogP6_exact : (q11EdgeS002G033082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F04LogP6 := by
  have hBridge1 : q11EdgeS002G033082F04LogP6 = N3.frac (274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241) (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625) := rfl
  have hBridge2 : q11EdgeS002G033082F04LogP5 = N3.frac (3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049) (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625) := rfl
  have hBridge3 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hInt4 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge8 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge10 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge9.trans hBridge8
  have hInt11 : (663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3409019215800357477271554706925210175483091750563221237360217141262895132652658898701597464932937948823910240505049 : Int) * (80635426958762101337209 : Int) * (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 : Int) = (274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241 : Int) * 663472105609935888653292597724076710873194870912336842027276826180684860479272413941564645794119929569464087013242197265625 * 3667452804296783078780025 := rfl
  have hBridge15 : (q11EdgeS002G033082F04LogP5 * (q11EdgeS002G033082F04LogY ^ 2)) = N3.frac (274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241) (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241 : Int) * 2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 = (274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241 : Int) * 2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 := rfl
  have hBridge19 : (q11EdgeS002G033082F04LogP5 * (q11EdgeS002G033082F04LogY ^ 2)) = q11EdgeS002G033082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04LogY ^ 2) 5 q11EdgeS002G033082F04LogP5 q11EdgeS002G033082F04LogP6 q11EdgeS002G033082F04LogP5_exact hBridge19
def q11EdgeS002G033082F04LogPositive : QI := ⟨((2122124398653 : Rat) / 549755813888), ((530531099673 : Rat) / 137438953472)⟩
theorem q11EdgeS002G033082F04LogPositive_exact : logPos q11EdgeS002G033082F04LogArgument q11EdgeS002G033082F04LogK = q11EdgeS002G033082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082F04LogArgument q11EdgeS002G033082F04LogK q11EdgeS002G033082F04LogDown q11EdgeS002G033082F04LogUp q11EdgeS002G033082F04LogY q11EdgeS002G033082F04LogH0 q11EdgeS002G033082F04LogP6 q11EdgeS002G033082F04LogPositive
    q11EdgeS002G033082F04LogDown_exact q11EdgeS002G033082F04LogUp_exact q11EdgeS002G033082F04LogY_exact q11EdgeS002G033082F04LogH0_exact q11EdgeS002G033082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F04LogDown = N3.frac (815547850229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082F04LogUp = N3.frac (407773925115) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082F04LogY = N3.frac (-283963777547) (1915059478005) := rfl
  have hBridge7 : q11EdgeS002G033082F04LogH0 = N3.frac (51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668) (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125) := rfl
  have hBridge8 : q11EdgeS002G033082F04LogP6 = N3.frac (274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241) (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815547850229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815547850228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915059478005 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915059478004 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283963777547 : Int) * 1 < (0 : Int) * 1915059478005 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283963777546 rfl
  have hBridge16 : q11EdgeS002G033082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082F04LogY) = N3.frac (283963777547) (1915059478005) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283963777547) (1915059478005))
  have hInt18 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283963777547 : Int) * (51466785581801815921373693226479377251709239561458297579950499932830172777034214169951015902270198876969181772028464821508668 : Int) * (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 : Int) = (-14614702852009917827737602266021810571887454728354475848910392210197625624587318822963925531558914246187125954286898251526802460884277396 : Int) * 1915059478005 * 51087352131965063426303530024753906737236005060249936836100315615912734256903975873500477726147234576848734700019649189453125 := rfl
  have hBridge22 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0) = N3.frac (-14614702852009917827737602266021810571887454728354475848910392210197625624587318822963925531558914246187125954286898251526802460884277396) (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14614702852009917827737602266021810571887454728354475848910392210197625624587318822963925531558914246187125954286898251526802460884277396 : Int) * (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 : Int) = (-29229405704019835655475204532043621143774909456708951697820784420395251249174637645927851063117828492374251908573796503053604921768554792 : Int) * 1 * 97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) = N3.frac (-29229405704019835655475204532043621143774909456708951697820784420395251249174637645927851063117828492374251908573796503053604921768554792) (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4659823519681242954512370913579922295202141763264085225815939775265365797740132320427289743738374702813391663658232956082656305913475735827985694241700439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283963777547 : Int) * (274887719976686182971752223675977755540931307984042019217028037613210477417202253042350712207547725042626592698500815272872028638416068241 : Int) * (4659823519681242954512370913579922295202141763264085225815939775265365797740132320427289743738374702813391663658232956082656305913475735827985694241700439453125 : Int) = (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827 : Int) * 1915059478005 * 2433252634291850799289332390951188845136947657266653567367481265993623823839357641772467682870324074811341208528342246109608609598979616015869140625 := rfl
  have hBridge32 : ((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) = N3.frac (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827) (4659823519681242954512370913579922295202141763264085225815939775265365797740132320427289743738374702813391663658232956082656305913475735827985694241700439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915059478005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283963777547 : Int) * (-283963777547 : Int) * (3667452804296783078780025 : Int) = (80635426958762101337209 : Int) * 1915059478005 * 1915059478005 := rfl
  have hBridge37 : (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) = N3.frac (80635426958762101337209) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082F04LogY ^ 2) = (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogY) := pow_two q11EdgeS002G033082F04LogY
  have hBridge39 : (q11EdgeS002G033082F04LogY ^ 2) = N3.frac (80635426958762101337209) (3667452804296783078780025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3667452804296783078780025 - (80635426958762101337209 : Int) * 1) * (3667452804296783078780025 : Int) = (3586817377338020977442816 : Int) * 1 * 3667452804296783078780025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2)) = N3.frac (3586817377338020977442816) (3667452804296783078780025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4659823519681242954512370913579922295202141763264085225815939775265365797740132320427289743738374702813391663658232956082656305913475735827985694241700439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3667452804296783078780025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4557369069927519047448257575306510487751234781315158478707805522976363597089840993977037745258955853585421654298074771637162843532462872849934398259200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3586817377338020977442816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827 : Int) * 3667452804296783078780025 * (4557369069927519047448257575306510487751234781315158478707805522976363597089840993977037745258955853585421654298074771637162843532462872849934398259200000000000 : Int) = (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827 : Int) * 4659823519681242954512370913579922295202141763264085225815939775265365797740132320427289743738374702813391663658232956082656305913475735827985694241700439453125 * (3586817377338020977442816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))) = N3.frac (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827) (4557369069927519047448257575306510487751234781315158478707805522976363597089840993977037745258955853585421654298074771637162843532462872849934398259200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4557369069927519047448257575306510487751234781315158478707805522976363597089840993977037745258955853585421654298074771637162843532462872849934398259200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827 : Int) * (2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 : Int) = (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827 : Int) * 1 * 4557369069927519047448257575306510487751234781315158478707805522976363597089840993977037745258955853585421654298074771637162843532462872849934398259200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2)))) = N3.frac (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827) (2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G033082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G033082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G033082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407773925115 : Int) * 1099511627776 - (815547850229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G033082F04LogUp - q11EdgeS002G033082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815547850229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815547850229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815547850229 : Int) = (1 : Int) * 1099511627776 * (815547850229 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082F04LogUp - q11EdgeS002G033082F04LogDown) / q11EdgeS002G033082F04LogDown) = N3.frac (1) (815547850229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5013105976920270952193083332837161536526358259446674326578586075273999956798825093374741519784851438943963819727882248800879127885709160134927838085120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29229405704019835655475204532043621143774909456708951697820784420395251249174637645927851063117828492374251908573796503053604921768554792 : Int) * 2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 - (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827 : Int) * 97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625) * (5013105976920270952193083332837161536526358259446674326578586075273999956798825093374741519784851438943963819727882248800879127885709160134927838085120000000000 : Int) = (-1497722004578033907060439478090442573527595474926768054737928041598284122539558902348856857488441043353895034339091239859485334738233242991922876993886589469109 : Int) * 97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 * 2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) = N3.frac (-1497722004578033907060439478090442573527595474926768054737928041598284122539558902348856857488441043353895034339091239859485334738233242991922876993886589469109) (5013105976920270952193083332837161536526358259446674326578586075273999956798825093374741519784851438943963819727882248800879127885709160134927838085120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5013105976920270952193083332837161536526358259446674326578586075273999956798825093374741519784851438943963819727882248800879127885709160134927838085120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (244780565279310105087552897111189528150701086887044644852470023206738279140567631512438550770744699167185733385150500429730426166294392584713273344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1497722004578033907060439478090442573527595474926768054737928041598284122539558902348856857488441043353895034339091239859485334738233242991922876993886589469109 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 5013105976920270952193083332837161536526358259446674326578586075273999956798825093374741519784851438943963819727882248800879127885709160134927838085120000000000) * (244780565279310105087552897111189528150701086887044644852470023206738279140567631512438550770744699167185733385150500429730426166294392584713273344000000000000000000000 : Int) = (944882794820553834441008923938839673103286032352628559673462773009200174952432182400222277681101767019226658259399486205211648761352490224986435446515566254576531792063 : Int) * 5013105976920270952193083332837161536526358259446674326578586075273999956798825093374741519784851438943963819727882248800879127885709160134927838085120000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) + ((q11EdgeS002G033082F04LogK : Rat) * L2.lo)) = N3.frac (944882794820553834441008923938839673103286032352628559673462773009200174952432182400222277681101767019226658259399486205211648761352490224986435446515566254576531792063) (244780565279310105087552897111189528150701086887044644852470023206738279140567631512438550770744699167185733385150500429730426166294392584713273344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8355176628200451586988472221395269227543930432411123877630976792123333261331375155624569199641419064906606366213137081334798546476181933558213063475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29229405704019835655475204532043621143774909456708951697820784420395251249174637645927851063117828492374251908573796503053604921768554792 : Int) * 2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 + (78058155365861743287619187828727933982145364593588252970844848787259648837788087694025281611261099488390338861623659948543972844077793700417695584827 : Int) * 97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625) * (8355176628200451586988472221395269227543930432411123877630976792123333261331375155624569199641419064906606366213137081334798546476181933558213063475200000000000 : Int) = (-2496203340390963372417746346041530245135320942342214084210232880877611313126027412437648786057883007107243660983622914780568718274399604129967641186747881493117 : Int) * 97835317906498638240073554995894061364795636547173782612176491663225590937658809603714938786353652388514224932464359639997322913916015625 * 2278684534963759523724128787653255243875617390657579239353902761488181798544920496988518872629477926792710827149037385818581421766231436424967199129600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) = N3.frac (-2496203340390963372417746346041530245135320942342214084210232880877611313126027412437648786057883007107243660983622914780568718274399604129967641186747881493117) (8355176628200451586988472221395269227543930432411123877630976792123333261331375155624569199641419064906606366213137081334798546476181933558213063475200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8355176628200451586988472221395269227543930432411123877630976792123333261331375155624569199641419064906606366213137081334798546476181933558213063475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815547850229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1193596661171493083855496031627895603934847204630160553947282398874761894475910736517795599948774152129515195173305297333542649496597419079744723353600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2496203340390963372417746346041530245135320942342214084210232880877611313126027412437648786057883007107243660983622914780568718274399604129967641186747881493117 : Int) * 815547850229 + (1 : Int) * 8355176628200451586988472221395269227543930432411123877630976792123333261331375155624569199641419064906606366213137081334798546476181933558213063475200000000000) * (1193596661171493083855496031627895603934847204630160553947282398874761894475910736517795599948774152129515195173305297333542649496597419079744723353600000000000 : Int) = (-356600477197245501234571154763755060402630793988919589139127620779355829226618418605506768730909993207950837252989693324821042859133563394439430348278268784731 : Int) * 8355176628200451586988472221395269227543930432411123877630976792123333261331375155624569199641419064906606366213137081334798546476181933558213063475200000000000 * 815547850229 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) + ((q11EdgeS002G033082F04LogUp - q11EdgeS002G033082F04LogDown) / q11EdgeS002G033082F04LogDown)) = N3.frac (-356600477197245501234571154763755060402630793988919589139127620779355829226618418605506768730909993207950837252989693324821042859133563394439430348278268784731) (1193596661171493083855496031627895603934847204630160553947282398874761894475910736517795599948774152129515195173305297333542649496597419079744723353600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1193596661171493083855496031627895603934847204630160553947282398874761894475910736517795599948774152129515195173305297333542649496597419079744723353600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11656217394252862147026328433866168007176242232716411659641429676511346625741315786306597655749747579389796827864309544272877436490209170700632064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-356600477197245501234571154763755060402630793988919589139127620779355829226618418605506768730909993207950837252989693324821042859133563394439430348278268784731 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1193596661171493083855496031627895603934847204630160553947282398874761894475910736517795599948774152129515195173305297333542649496597419079744723353600000000000) * (11656217394252862147026328433866168007176242232716411659641429676511346625741315786306597655749747579389796827864309544272877436490209170700632064000000000000000000000 : Int) = (44994418801791632559656766243981653298700247820759304435652129313407015598895656985244430514016871770355542987694719852147589528182520856668072782373211756947023200637 : Int) * 1193596661171493083855496031627895603934847204630160553947282398874761894475910736517795599948774152129515195173305297333542649496597419079744723353600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) + ((q11EdgeS002G033082F04LogUp - q11EdgeS002G033082F04LogDown) / q11EdgeS002G033082F04LogDown)) + ((q11EdgeS002G033082F04LogK : Rat) * L2.hi)) = N3.frac (44994418801791632559656766243981653298700247820759304435652129313407015598895656985244430514016871770355542987694719852147589528182520856668072782373211756947023200637) (11656217394252862147026328433866168007176242232716411659641429676511346625741315786306597655749747579389796827864309544272877436490209170700632064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (244780565279310105087552897111189528150701086887044644852470023206738279140567631512438550770744699167185733385150500429730426166294392584713273344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244248797306 : Int) * 244780565279310105087552897111189528150701086887044644852470023206738279140567631512438550770744699167185733385150500429730426166294392584713273344000000000000000000000 ≤ (944882794820553834441008923938839673103286032352628559673462773009200174952432182400222277681101767019226658259399486205211648761352490224986435446515566254576531792063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88632844813277612913665833847032465516985091051604783267631548306414880296230349403669718116985770838620401062919682101642604184848994191846828627818080259803487141888 rfl
  have hInt115 : (944882794820553834441008923938839673103286032352628559673462773009200174952432182400222277681101767019226658259399486205211648761352490224986435446515566254576531792063 : Int) * 1099511627776 < ((4244248797306 : Int)+1) * 244780565279310105087552897111189528150701086887044644852470023206738279140567631512438550770744699167185733385150500429730426166294392584713273344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156147720466032492173887063264157062633715995835439861584838474900323398844337282108768832653758928328565332322230818328087821981445398392866444716181919740196512858111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) + ((q11EdgeS002G033082F04LogK : Rat) * L2.lo))) = N3.frac (4244248797306) 1099511627776 := root129_rdn_cert (4244248797306 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11656217394252862147026328433866168007176242232716411659641429676511346625741315786306597655749747579389796827864309544272877436490209170700632064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244248797384 : Int)-1) * 11656217394252862147026328433866168007176242232716411659641429676511346625741315786306597655749747579389796827864309544272877436490209170700632064000000000000000000000 < (44994418801791632559656766243981653298700247820759304435652129313407015598895656985244430514016871770355542987694719852147589528182520856668072782373211756947023200637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461277522514695698135768305193616561934500621112727928543342303552802935238487970501865520125429020759714807289356518129100745907291526042370705962355530025310093311 rfl
  have hInt119 : (44994418801791632559656766243981653298700247820759304435652129313407015598895656985244430514016871770355542987694719852147589528182520856668072782373211756947023200637 : Int) * 1099511627776 ≤ (4244248797384 : Int) * 11656217394252862147026328433866168007176242232716411659641429676511346625741315786306597655749747579389796827864309544272877436490209170700632064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11194939871738166448890560128672551445241741611603683731098087372958543690502827815804732135624318558630082020574953026143776690582917644658261358037644469974689906688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) + ((q11EdgeS002G033082F04LogUp - q11EdgeS002G033082F04LogDown) / q11EdgeS002G033082F04LogDown)) + ((q11EdgeS002G033082F04LogK : Rat) * L2.hi))) = N3.frac (4244248797384) 1099511627776 := root129_rup_cert (4244248797384 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082F04LogPositive.lo = N3.frac (2122124398653) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G033082F04LogPositive.hi = N3.frac (530531099673) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244248797306 : Int) * 549755813888 = (2122124398653 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) + ((q11EdgeS002G033082F04LogK : Rat) * L2.lo))) = q11EdgeS002G033082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244248797384 : Int) * 137438953472 = (530531099673 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082F04LogY * q11EdgeS002G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F04LogY) * q11EdgeS002G033082F04LogP6) / ((1 : Rat) - (q11EdgeS002G033082F04LogY ^ 2))))) + ((q11EdgeS002G033082F04LogUp - q11EdgeS002G033082F04LogDown) / q11EdgeS002G033082F04LogDown)) + ((q11EdgeS002G033082F04LogK : Rat) * L2.hi))) = q11EdgeS002G033082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082F04LogValue : QI := ⟨((2122124398653 : Rat) / 549755813888), ((530531099673 : Rat) / 137438953472)⟩
theorem q11EdgeS002G033082F04LogValue_exact : logI q11EdgeS002G033082F04LogArgument = q11EdgeS002G033082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082F04LogArgument q11EdgeS002G033082F04LogK q11EdgeS002G033082F04LogPositive q11EdgeS002G033082F04LogValue q11EdgeS002G033082F04LogK_exact q11EdgeS002G033082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F04LogArgument = N3.frac (17533980314719466366038272405801301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (17533980314719466366038272405801301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17533980314719466366038272405801300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F04LogPositive.lo = N3.frac (2122124398653) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G033082F04LogPositive.hi = N3.frac (530531099673) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G033082F04LogValue.lo = N3.frac (2122124398653) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G033082F04LogValue.hi = N3.frac (530531099673) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2122124398653 : Int) * 549755813888 = (2122124398653 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G033082F04LogPositive.lo = q11EdgeS002G033082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530531099673 : Int) * 137438953472 = (530531099673 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G033082F04LogPositive.hi = q11EdgeS002G033082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082F04AtanMagnitude : Rat := ((132361055978439401 : Rat) / 3811977832031250)
def q11EdgeS002G033082F04AtanReduced : Rat := ((3811977832031250 : Rat) / 132361055978439401)
def q11EdgeS002G033082F04AtanRatio : Rat := ((3811977832031250 : Rat) / 132361055978439401)
def q11EdgeS002G033082F04AtanDown : Rat := ((15832881961 : Rat) / 549755813888)
def q11EdgeS002G033082F04AtanUp : Rat := ((31665763923 : Rat) / 1099511627776)
def q11EdgeS002G033082F04AtanIndex : Nat := 0
theorem q11EdgeS002G033082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082F04AtanArgument = q11EdgeS002G033082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082F04AtanArgument = N3.frac (132361055978439401) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (132361055978439401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132361055978439401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082F04AtanMagnitude = N3.frac (132361055978439401) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (132361055978439401 : Int) * 3811977832031250 = (132361055978439401 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082F04AtanArgument = q11EdgeS002G033082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082F04AtanMagnitude = q11EdgeS002G033082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G033082F04AtanMagnitude = N3.frac (132361055978439401) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (132361055978439401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128549078146408150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (132361055978439401 : Int) = (3811977832031250 : Int) * 1 * (132361055978439401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082F04AtanMagnitude) = N3.frac (3811977832031250) (132361055978439401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082F04AtanReduced = N3.frac (3811977832031250) (132361055978439401) := rfl
  have hInt14 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 132361055978439401 = (3811977832031250 : Int) * 132361055978439401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082F04AtanMagnitude) = q11EdgeS002G033082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082F04AtanIndex_exact : atIdx q11EdgeS002G033082F04AtanReduced = q11EdgeS002G033082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G033082F04AtanReduced = N3.frac (3811977832031250) (132361055978439401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (132361055978439401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132361055978439400 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3811977832031250 : Int) * 8 < (1 : Int) * 132361055978439401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101865233322189400 rfl
  have hBridge13 : q11EdgeS002G033082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082F04AtanIndex]
theorem q11EdgeS002G033082F04AtanRatio_exact : (q11EdgeS002G033082F04AtanReduced - (q11EdgeS002G033082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082F04AtanReduced * ((q11EdgeS002G033082F04AtanIndex : Rat) / 4)) = q11EdgeS002G033082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G033082F04AtanReduced = N3.frac (3811977832031250) (132361055978439401) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 1 - (0 : Int) * 132361055978439401) * (132361055978439401 : Int) = (3811977832031250 : Int) * 132361055978439401 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082F04AtanReduced - ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3811977832031250) (132361055978439401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 132361055978439401 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082F04AtanReduced * ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082F04AtanReduced * ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3811977832031250 : Int) * 1 * (132361055978439401 : Int) = (3811977832031250 : Int) * 132361055978439401 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F04AtanReduced - ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F04AtanReduced * ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3811977832031250) (132361055978439401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082F04AtanRatio = N3.frac (3811977832031250) (132361055978439401) := rfl
  have hInt35 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (132361055978439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3811977832031250 : Int) * 132361055978439401 = (3811977832031250 : Int) * 132361055978439401 := rfl
  have hBridge38 : ((q11EdgeS002G033082F04AtanReduced - ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F04AtanReduced * ((q11EdgeS002G033082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082F04AtanDown_exact : rdn q11EdgeS002G033082F04AtanRatio = q11EdgeS002G033082F04AtanDown := by
  have hBridge1 : q11EdgeS002G033082F04AtanRatio = N3.frac (3811977832031250) (132361055978439401) := rfl
  have hInt2 : 0 < (132361055978439401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31665763922 : Int) * 132361055978439401 ≤ (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62818405950909278 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 < ((31665763922 : Int)+1) * 132361055978439401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69542650027530122 rfl
  have hBridge5 : (rdn q11EdgeS002G033082F04AtanRatio) = N3.frac (31665763922) 1099511627776 := root129_rdn_cert (31665763922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31665763922 : Int) * 549755813888 = (15832881961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082F04AtanRatio) = q11EdgeS002G033082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082F04AtanUp_exact : rup q11EdgeS002G033082F04AtanRatio = q11EdgeS002G033082F04AtanUp := by
  have hBridge1 : q11EdgeS002G033082F04AtanRatio = N3.frac (3811977832031250) (132361055978439401) := rfl
  have hInt2 : 0 < (132361055978439401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31665763923 : Int)-1) * 132361055978439401 < (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62818405950909277 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 ≤ (31665763923 : Int) * 132361055978439401 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69542650027530123 rfl
  have hBridge5 : (rup q11EdgeS002G033082F04AtanRatio) = N3.frac (31665763923) 1099511627776 := root129_rup_cert (31665763923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F04AtanUp = N3.frac (31665763923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31665763923 : Int) * 1099511627776 = (31665763923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082F04AtanRatio) = q11EdgeS002G033082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082F04AtanH0 : Rat := ((8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G033082F04AtanH1 : Rat := ((9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G033082F04AtanH2 : Rat := ((19120313625507335615390924264161394507427957776520539157404021604341272117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G033082F04AtanH3 : Rat := ((9037211556074505223872350208813226358353385184799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G033082F04AtanH4 : Rat := ((3322289882579511597592295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G033082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F04AtanP1 : Rat := ((250680151190959205521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G033082F04AtanP2 : Rat := ((62840538201122165986154045515211516881441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G033082F04AtanP3 : Rat := ((15752875617178552188254499366392761866683543361540252909635761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G033082F04AtanP4 : Rat := ((3948933241406694269040567193066857096807232212792792551410562284965364526050236481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G033082F04AtanP5 : Rat := ((989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G033082F04AtanP6 : Rat := ((248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G033082F04AtanH6_exact : hsum (-q11EdgeS002G033082F04AtanDown ^ 2) 6 0 = q11EdgeS002G033082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge8 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (-250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082F04AtanH5_exact : hsum (-q11EdgeS002G033082F04AtanDown ^ 2) 5 1 = q11EdgeS002G033082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge8 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (-250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-250680151190959205521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH6)) = q11EdgeS002G033082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F04AtanDown ^ 2) 5 0 q11EdgeS002G033082F04AtanH6 q11EdgeS002G033082F04AtanH5 q11EdgeS002G033082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1deb30ac9bfc91a : q11EdgeS002G033082F04AtanH4 = N3.frac (3322289882579511597592295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanH4_exact : hsum (-q11EdgeS002G033082F04AtanDown ^ 2) 4 2 = q11EdgeS002G033082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge8 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (-250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F04AtanH4 = N3.frac (3322289882579511597592295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1deb30ac9bfc91a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-250680151190959205521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-250680151190959205521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH5) = N3.frac (-250680151190959205521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-250680151190959205521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322289882579511597592295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH5)) = N3.frac (3322289882579511597592295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322289882579511597592295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322289882579511597592295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH5)) = q11EdgeS002G033082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F04AtanDown ^ 2) 4 1 q11EdgeS002G033082F04AtanH5 q11EdgeS002G033082F04AtanH4 q11EdgeS002G033082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8150463a29eaf97 : q11EdgeS002G033082F04AtanH3 = N3.frac (9037211556074505223872350208813226358353385184799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanH3_exact : hsum (-q11EdgeS002G033082F04AtanDown ^ 2) 3 3 = q11EdgeS002G033082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge8 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (-250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F04AtanH3 = N3.frac (9037211556074505223872350208813226358353385184799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8150463a29eaf97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F04AtanH4 = N3.frac (3322289882579511597592295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1deb30ac9bfc91a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-250680151190959205521 : Int) * (3322289882579511597592295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-832832130065226073278527659824975109671060695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH4) = N3.frac (-832832130065226073278527659824975109671060695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-832832130065226073278527659824975109671060695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037211556074505223872350208813226358353385184799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH4)) = N3.frac (9037211556074505223872350208813226358353385184799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037211556074505223872350208813226358353385184799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037211556074505223872350208813226358353385184799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH4)) = q11EdgeS002G033082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F04AtanDown ^ 2) 3 2 q11EdgeS002G033082F04AtanH4 q11EdgeS002G033082F04AtanH3 q11EdgeS002G033082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78a1eb19d6b6dc46 : q11EdgeS002G033082F04AtanH2 = N3.frac (19120313625507335615390924264161394507427957776520539157404021604341272117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanH2_exact : hsum (-q11EdgeS002G033082F04AtanDown ^ 2) 2 4 = q11EdgeS002G033082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge8 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (-250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F04AtanH2 = N3.frac (19120313625507335615390924264161394507427957776520539157404021604341272117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78a1eb19d6b6dc46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F04AtanH3 = N3.frac (9037211556074505223872350208813226358353385184799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8150463a29eaf97
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-250680151190959205521 : Int) * (9037211556074505223872350208813226358353385184799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2265449559221440675643797214104009353303258867154474701299108806075279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH3) = N3.frac (-2265449559221440675643797214104009353303258867154474701299108806075279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2265449559221440675643797214104009353303258867154474701299108806075279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19120313625507335615390924264161394507427957776520539157404021604341272117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH3)) = N3.frac (19120313625507335615390924264161394507427957776520539157404021604341272117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19120313625507335615390924264161394507427957776520539157404021604341272117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19120313625507335615390924264161394507427957776520539157404021604341272117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH3)) = q11EdgeS002G033082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F04AtanDown ^ 2) 2 3 q11EdgeS002G033082F04AtanH3 q11EdgeS002G033082F04AtanH2 q11EdgeS002G033082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97910efa53b0453f : q11EdgeS002G033082F04AtanH1 = N3.frac (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanH1_exact : hsum (-q11EdgeS002G033082F04AtanDown ^ 2) 1 5 = q11EdgeS002G033082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge8 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (-250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F04AtanH1 = N3.frac (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97910efa53b0453f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F04AtanH2 = N3.frac (19120313625507335615390924264161394507427957776520539157404021604341272117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78a1eb19d6b6dc46
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-250680151190959205521 : Int) * (19120313625507335615390924264161394507427957776520539157404021604341272117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4793083110460736242913106748242100780810752505497688960727348729019975080196978795012789757957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH2) = N3.frac (-4793083110460736242913106748242100780810752505497688960727348729019975080196978795012789757957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4793083110460736242913106748242100780810752505497688960727348729019975080196978795012789757957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH2)) = N3.frac (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH2)) = q11EdgeS002G033082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F04AtanDown ^ 2) 1 4 q11EdgeS002G033082F04AtanH2 q11EdgeS002G033082F04AtanH1 q11EdgeS002G033082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_112184d9b68b0ba3 : q11EdgeS002G033082F04AtanH0 = N3.frac (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanH0_exact : hsum (-q11EdgeS002G033082F04AtanDown ^ 2) 0 6 = q11EdgeS002G033082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge8 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (-250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F04AtanH0 = N3.frac (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_112184d9b68b0ba3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F04AtanH1 = N3.frac (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97910efa53b0453f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-250680151190959205521 : Int) * (9632179676610832799562751231633916853774360041720806800448776780312635428344177377753898188412923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2414596257631288112911270550028097465003378500301061872345539911362897676610041280420452875312163485511425943969347883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH1) = N3.frac (-2414596257631288112911270550028097465003378500301061872345539911362897676610041280420452875312163485511425943969347883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2414596257631288112911270550028097465003378500301061872345539911362897676610041280420452875312163485511425943969347883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH1)) = N3.frac (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F04AtanDown ^ 2)) * q11EdgeS002G033082F04AtanH1)) = q11EdgeS002G033082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F04AtanDown ^ 2) 0 5 q11EdgeS002G033082F04AtanH1 q11EdgeS002G033082F04AtanH0 q11EdgeS002G033082F04AtanH1_exact hBridge33
theorem q11EdgeS002G033082F04AtanP0_exact : (q11EdgeS002G033082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c82521239f5c41ae : q11EdgeS002G033082F04AtanP1 = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanP1_exact : (q11EdgeS002G033082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G033082F04AtanP1 = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c82521239f5c41ae
  have hBridge2 : q11EdgeS002G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge10 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (250680151190959205521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04AtanP0 * (q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250680151190959205521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (250680151190959205521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F04AtanP0 * (q11EdgeS002G033082F04AtanDown ^ 2)) = q11EdgeS002G033082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04AtanDown ^ 2) 0 q11EdgeS002G033082F04AtanP0 q11EdgeS002G033082F04AtanP1 q11EdgeS002G033082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a01c31bf7e1c390 : q11EdgeS002G033082F04AtanP2 = N3.frac (62840538201122165986154045515211516881441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanP2_exact : (q11EdgeS002G033082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G033082F04AtanP2 = N3.frac (62840538201122165986154045515211516881441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a01c31bf7e1c390
  have hBridge2 : q11EdgeS002G033082F04AtanP1 = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c82521239f5c41ae
  have hBridge3 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge10 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250680151190959205521 : Int) * (250680151190959205521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (62840538201122165986154045515211516881441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04AtanP1 * (q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (62840538201122165986154045515211516881441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62840538201122165986154045515211516881441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (62840538201122165986154045515211516881441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F04AtanP1 * (q11EdgeS002G033082F04AtanDown ^ 2)) = q11EdgeS002G033082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04AtanDown ^ 2) 1 q11EdgeS002G033082F04AtanP1 q11EdgeS002G033082F04AtanP2 q11EdgeS002G033082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fbb8282c6df8a1b : q11EdgeS002G033082F04AtanP3 = N3.frac (15752875617178552188254499366392761866683543361540252909635761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanP3_exact : (q11EdgeS002G033082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G033082F04AtanP3 = N3.frac (15752875617178552188254499366392761866683543361540252909635761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fbb8282c6df8a1b
  have hBridge2 : q11EdgeS002G033082F04AtanP2 = N3.frac (62840538201122165986154045515211516881441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a01c31bf7e1c390
  have hBridge3 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge10 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62840538201122165986154045515211516881441 : Int) * (250680151190959205521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15752875617178552188254499366392761866683543361540252909635761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04AtanP2 * (q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (15752875617178552188254499366392761866683543361540252909635761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15752875617178552188254499366392761866683543361540252909635761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15752875617178552188254499366392761866683543361540252909635761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F04AtanP2 * (q11EdgeS002G033082F04AtanDown ^ 2)) = q11EdgeS002G033082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04AtanDown ^ 2) 2 q11EdgeS002G033082F04AtanP2 q11EdgeS002G033082F04AtanP3 q11EdgeS002G033082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_81ad6ae3c3165df9 : q11EdgeS002G033082F04AtanP4 = N3.frac (3948933241406694269040567193066857096807232212792792551410562284965364526050236481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanP4_exact : (q11EdgeS002G033082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G033082F04AtanP4 = N3.frac (3948933241406694269040567193066857096807232212792792551410562284965364526050236481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81ad6ae3c3165df9
  have hBridge2 : q11EdgeS002G033082F04AtanP3 = N3.frac (15752875617178552188254499366392761866683543361540252909635761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fbb8282c6df8a1b
  have hBridge3 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge10 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15752875617178552188254499366392761866683543361540252909635761 : Int) * (250680151190959205521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3948933241406694269040567193066857096807232212792792551410562284965364526050236481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04AtanP3 * (q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (3948933241406694269040567193066857096807232212792792551410562284965364526050236481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3948933241406694269040567193066857096807232212792792551410562284965364526050236481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3948933241406694269040567193066857096807232212792792551410562284965364526050236481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F04AtanP3 * (q11EdgeS002G033082F04AtanDown ^ 2)) = q11EdgeS002G033082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04AtanDown ^ 2) 3 q11EdgeS002G033082F04AtanP3 q11EdgeS002G033082F04AtanP4 q11EdgeS002G033082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fa89fc91af0c351 : q11EdgeS002G033082F04AtanP5 = N3.frac (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanP5_exact : (q11EdgeS002G033082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G033082F04AtanP5 = N3.frac (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2fa89fc91af0c351
  have hBridge2 : q11EdgeS002G033082F04AtanP4 = N3.frac (3948933241406694269040567193066857096807232212792792551410562284965364526050236481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81ad6ae3c3165df9
  have hBridge3 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge10 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3948933241406694269040567193066857096807232212792792551410562284965364526050236481 : Int) * (250680151190959205521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04AtanP4 * (q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F04AtanP4 * (q11EdgeS002G033082F04AtanDown ^ 2)) = q11EdgeS002G033082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04AtanDown ^ 2) 4 q11EdgeS002G033082F04AtanP4 q11EdgeS002G033082F04AtanP5 q11EdgeS002G033082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9016a3ca65ff141 : q11EdgeS002G033082F04AtanP6 = N3.frac (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanP6_exact : (q11EdgeS002G033082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G033082F04AtanP6 = N3.frac (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9016a3ca65ff141
  have hBridge2 : q11EdgeS002G033082F04AtanP5 = N3.frac (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2fa89fc91af0c351
  have hBridge3 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15832881961 : Int) * (15832881961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250680151190959205521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F04AtanDown ^ 2) = (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanDown) := pow_two q11EdgeS002G033082F04AtanDown
  have hBridge10 : (q11EdgeS002G033082F04AtanDown ^ 2) = N3.frac (250680151190959205521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (989919181998834726208413647150576428230322639637711017541145494802350130985189127539498497545930811601 : Int) * (250680151190959205521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F04AtanP5 * (q11EdgeS002G033082F04AtanDown ^ 2)) = N3.frac (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F04AtanP5 * (q11EdgeS002G033082F04AtanDown ^ 2)) = q11EdgeS002G033082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F04AtanDown ^ 2) 5 q11EdgeS002G033082F04AtanP5 q11EdgeS002G033082F04AtanP6 q11EdgeS002G033082F04AtanP5_exact hBridge19
def q11EdgeS002G033082F04AtanSeries : QI := ⟨((41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Rat) / (3465 * 2 ^ 507)), ((41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS002G033082F04AtanShifted : QI := ⟨((41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Rat) / (3465 * 2 ^ 507)), ((41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS002G033082F04AtanPositive : QI := ⟨((42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767 : Rat) / (66089630126953125 * 2 ^ 507)), ((42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS002G033082F04AtanValue : QI := ⟨((1695451812757 : Rat) / 1099511627776), ((1695451812759 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4af647b3f4b2499b : q11EdgeS002G033082F04AtanSeries.lo = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e110fbbd6bdd441 : q11EdgeS002G033082F04AtanSeries.hi = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanSeries_exact : atser q11EdgeS002G033082F04AtanRatio = q11EdgeS002G033082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082F04AtanRatio q11EdgeS002G033082F04AtanDown q11EdgeS002G033082F04AtanUp q11EdgeS002G033082F04AtanH0 q11EdgeS002G033082F04AtanP6 q11EdgeS002G033082F04AtanSeries
    q11EdgeS002G033082F04AtanDown_exact q11EdgeS002G033082F04AtanUp_exact q11EdgeS002G033082F04AtanH0_exact q11EdgeS002G033082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F04AtanDown = N3.frac (15832881961) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082F04AtanUp = N3.frac (31665763923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082F04AtanH0 = N3.frac (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_112184d9b68b0ba3
  have hBridge7 : q11EdgeS002G033082F04AtanP6 = N3.frac (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9016a3ca65ff141
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15832881961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15832881961 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15832881961 : Int) * (8735374297854808422002088662057819699949479602118116391211868005414168362370611383906807231807966729019766397186470168277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (138306150143088437261827745081817878666320548203713382401716803872035036598394564176799333925596701839985234602447624680577547751197 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanH0) = N3.frac (138306150143088437261827745081817878666320548203713382401716803872035036598394564176799333925596701839985234602447624680577547751197) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15832881961 : Int) * (248153090210298551514464474602711445491426042275152270438294880530668484605962205191761742641956839925835347740761690049121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3928978585557041632697793810512612687009434164903881781150672577552671157188945191628425040885762932602323055100867866778601084806281 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanP6) = N3.frac (3928978585557041632697793810512612687009434164903881781150672577552671157188945191628425040885762932602323055100867866778601084806281) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3928978585557041632697793810512612687009434164903881781150672577552671157188945191628425040885762932602323055100867866778601084806281 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (302229121965926279438291831577893283616110320377221675473128659811743935168380399356032695452750994815563311930835989752200083446637 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanP6) / (13 : Rat)) = N3.frac (302229121965926279438291831577893283616110320377221675473128659811743935168380399356032695452750994815563311930835989752200083446637) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((138306150143088437261827745081817878666320548203713382401716803872035036598394564176799333925596701839985234602447624680577547751197 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (302229121965926279438291831577893283616110320377221675473128659811743935168380399356032695452750994815563311930835989752200083446637 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanH0) - ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanP6) / (13 : Rat))) = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((138306150143088437261827745081817878666320548203713382401716803872035036598394564176799333925596701839985234602447624680577547751197 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (302229121965926279438291831577893283616110320377221675473128659811743935168380399356032695452750994815563311930835989752200083446637 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (41800468979869287782402257919260317042566919033345855754729520643527364278792586935561300304268568624308173647980711073541886944448068524250948284649420373 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanH0) + ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanP6) / (13 : Rat))) = N3.frac (41800468979869287782402257919260317042566919033345855754729520643527364278792586935561300304268568624308173647980711073541886944448068524250948284649420373) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31665763923 : Int) * 549755813888 - (15832881961 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G033082F04AtanUp - q11EdgeS002G033082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((41800468979869287782402257919260317042566919033345855754729520643527364278792586935561300304268568624308173647980711073541886944448068524250948284649420373 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanH0) + ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F04AtanUp - q11EdgeS002G033082F04AtanDown)) = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082F04AtanSeries.lo = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4af647b3f4b2499b
  have hBridge52 : q11EdgeS002G033082F04AtanSeries.hi = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e110fbbd6bdd441
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanH0) - ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanP6) / (13 : Rat))) = q11EdgeS002G033082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanH0) + ((q11EdgeS002G033082F04AtanDown * q11EdgeS002G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F04AtanUp - q11EdgeS002G033082F04AtanDown)) = q11EdgeS002G033082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a1b040688ac4026 : q11EdgeS002G033082F04AtanShifted.lo = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e93b6bb9009a96c4 : q11EdgeS002G033082F04AtanShifted.hi = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanShifted_exact : atanS q11EdgeS002G033082F04AtanReduced = q11EdgeS002G033082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082F04AtanReduced q11EdgeS002G033082F04AtanRatio q11EdgeS002G033082F04AtanIndex q11EdgeS002G033082F04AtanSeries q11EdgeS002G033082F04AtanShifted
    q11EdgeS002G033082F04AtanIndex_exact q11EdgeS002G033082F04AtanRatio_exact q11EdgeS002G033082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F04AtanSeries.lo = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4af647b3f4b2499b
  have hBridge5 : q11EdgeS002G033082F04AtanSeries.hi = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e110fbbd6bdd441
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082F04AtanSeries.lo) = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082F04AtanSeries.hi) = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082F04AtanShifted.lo = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a1b040688ac4026
  have hBridge17 : q11EdgeS002G033082F04AtanShifted.hi = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e93b6bb9009a96c4
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082F04AtanSeries.lo) = q11EdgeS002G033082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082F04AtanSeries.hi) = q11EdgeS002G033082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_62c66a9ae6d63886 : q11EdgeS002G033082F04AtanPositive.lo = N3.frac (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_575e783ed5168f40 : q11EdgeS002G033082F04AtanPositive.hi = N3.frac (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F04AtanPositive_exact : atanP q11EdgeS002G033082F04AtanMagnitude = q11EdgeS002G033082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082F04AtanMagnitude q11EdgeS002G033082F04AtanReduced q11EdgeS002G033082F04AtanShifted q11EdgeS002G033082F04AtanPositive
    q11EdgeS002G033082F04AtanReduced_exact q11EdgeS002G033082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F04AtanMagnitude = N3.frac (132361055978439401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (132361055978439401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128549078146408150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082F04AtanShifted.lo = N3.frac (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a1b040688ac4026
  have hBridge24 : q11EdgeS002G033082F04AtanShifted.hi = N3.frac (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e93b6bb9009a96c4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (41800468981189705107456568598183319288811220943675310413461713641296770878536472808975666499790646340020453882364109549657081518219153391893615998099895893 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F04AtanShifted.hi) = N3.frac (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (41800468979869287780307810104036447926059556640511055299269876123313218067763805323065914833551692456770867068493146679470033192767375115268201706364225963 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F04AtanShifted.lo) = N3.frac (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082F04AtanPositive.lo = N3.frac (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62c66a9ae6d63886
  have hBridge46 : q11EdgeS002G033082F04AtanPositive.hi = N3.frac (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_575e783ed5168f40
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F04AtanShifted.hi) = q11EdgeS002G033082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F04AtanShifted.lo) = q11EdgeS002G033082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082F04AtanValue_exact : atanI q11EdgeS002G033082F04AtanArgument = q11EdgeS002G033082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082F04AtanArgument q11EdgeS002G033082F04AtanMagnitude q11EdgeS002G033082F04AtanPositive q11EdgeS002G033082F04AtanValue
    q11EdgeS002G033082F04AtanMagnitude_exact q11EdgeS002G033082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F04AtanArgument = N3.frac (132361055978439401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (132361055978439401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132361055978439401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F04AtanPositive.lo = N3.frac (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62c66a9ae6d63886
  have hBridge10 : q11EdgeS002G033082F04AtanPositive.hi = N3.frac (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_575e783ed5168f40
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1695451812757 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9567048083336841413045542960101559892445606951222831639684920655935768211635375066623282109543410962618130183569565549878180467439966432646953817722177364784712559624192 rfl
  have hInt13 : (42699889132681582383329632761869176533207714564345560746884506080046568556470788763225749013693262844793877875704425718893713343769378791261050620676669314303267108120767 : Int) * 1099511627776 < ((1695451812757 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18124110257386136076201777107055742506066758013472528456896145238725129260391473890091881147070988218357998626249759757853601256025592373333962559468222635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS002G033082F04AtanPositive.lo) = N3.frac (1695451812757) 1099511627776 := root129_rdn_cert (1695451812757 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1695451812759 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9567048279494348570025619653756672581457457385070873104224232962181704044613207008498085606445269231781592836311850941742355415621033159968190384113019016168480067026943 rfl
  have hInt17 : (42699889132706767345304879754098969234427138121147340283973805528427776085308580481208989865537019714608917063528920804211036163215428586222893243049331388919414365787969 : Int) * 1099511627776 ≤ (1695451812759 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18124110061228628919221700413400629817054907579624486992356832932479193427413641948217077650169129949194535973507474365989426307844525646012725993077380983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS002G033082F04AtanPositive.hi) = N3.frac (1695451812759) 1099511627776 := root129_rup_cert (1695451812759 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082F04AtanValue.lo = N3.frac (1695451812757) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082F04AtanValue.hi = N3.frac (1695451812759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695451812757 : Int) * 1099511627776 = (1695451812757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082F04AtanPositive.lo) = q11EdgeS002G033082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695451812759 : Int) * 1099511627776 = (1695451812759 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082F04AtanPositive.hi) = q11EdgeS002G033082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082F04 : EV := ⟨⟨((922387158495 : Rat) / 137438953472), ((3689548634115 : Rat) / 549755813888)⟩, ⟨((2122124398653 : Rat) / 1099511627776), ((530531099673 : Rat) / 274877906944)⟩, ⟨((1695451812757 : Rat) / 1099511627776), ((1695451812759 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082F04AtU_exact : edge q11EdgeS002G033082F04U q11EdgeS002G033082Y = q11EdgeS002G033082F04 := by
  refine q11Edge082_exact q11EdgeS002G033082F04U q11EdgeS002G033082Y q11EdgeS002G033082F04LogArgument q11EdgeS002G033082F04AtanArgument q11EdgeS002G033082F04LogValue q11EdgeS002G033082F04AtanValue q11EdgeS002G033082F04
    q11EdgeS002G033082F04LogArgument_exact q11EdgeS002G033082F04AtanArgument_exact q11EdgeS002G033082F04LogValue_exact q11EdgeS002G033082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F04U = N3.frac (132361055978439401) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (132361055978439401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132361055978439401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082F04LogValue.lo = N3.frac (2122124398653) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G033082F04LogValue.hi = N3.frac (530531099673) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2122124398653 : Int) * (1099511627776 : Int) = (2122124398653 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.lo) = N3.frac (2122124398653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (530531099673 : Int) * (274877906944 : Int) = (530531099673 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.hi) = N3.frac (530531099673) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082F04AtanValue.lo = N3.frac (1695451812757) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082F04AtanValue.hi = N3.frac (1695451812759) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2122124398653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022612770877 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.lo) - (1 : Rat)) = N3.frac (1022612770877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (132361055978439401 : Int) * (1022612770877 : Int) * (21131254788956770921349120000 : Int) = (135354106210317622226842124677 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.lo) - (1 : Rat))) = N3.frac (135354106210317622226842124677) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1695451812757 : Int) * (16905003831165416737079296 : Int) = (5170419780405505337578125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.lo) = N3.frac (5170419780405505337578125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((135354106210317622226842124677 : Int) * 16905003831165416737079296 + (5170419780405505337578125 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (141817130935824503898814780927 : Int) * 21131254788956770921349120000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.lo)) = N3.frac (141817130935824503898814780927) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((530531099673 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255653192729 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.hi) - (1 : Rat)) = N3.frac (255653192729) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (132361055978439401 : Int) * (255653192729 : Int) * (5282813697239192730337280000 : Int) = (33838526553869925852500315329 : Int) * 19218764272370000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.hi) - (1 : Rat))) = N3.frac (33838526553869925852500315329) (5282813697239192730337280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1695451812759 : Int) * (16905003831165416737079296 : Int) = (5170419780411604502109375 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.hi) = N3.frac (5170419780411604502109375) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5282813697239192730337280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((33838526553869925852500315329 : Int) * 16905003831165416737079296 + (5170419780411604502109375 : Int) * 5282813697239192730337280000) * (10565627394478385460674560000 : Int) = (70908565470497104518818990033 : Int) * 5282813697239192730337280000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.hi)) = N3.frac (70908565470497104518818990033) (10565627394478385460674560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7379097267960 : Int) * 21131254788956770921349120000 ≤ (141817130935824503898814780927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12951790182634744824413028352 rfl
  have hInt80 : (141817130935824503898814780927 : Int) * 1099511627776 < ((7379097267960 : Int)+1) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8179464606322026096936091647 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.lo))) = N3.frac (7379097267960) 1099511627776 := root129_rdn_cert (7379097267960 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10565627394478385460674560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7379097268230 : Int)-1) * 10565627394478385460674560000 < (70908565470497104518818990033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6397582131355552687595716607 rfl
  have hInt84 : (70908565470497104518818990033 : Int) * 1099511627776 ≤ (7379097268230 : Int) * 10565627394478385460674560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4168045263122832773078843392 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.hi))) = N3.frac (7379097268230) 1099511627776 := root129_rup_cert (7379097268230 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082F04.g.lo = N3.frac (922387158495) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7379097267960 : Int) * 137438953472 = (922387158495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.lo))) = q11EdgeS002G033082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082F04.g.hi = N3.frac (3689548634115) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7379097268230 : Int) * 549755813888 = (3689548634115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F04AtanValue.hi))) = q11EdgeS002G033082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082F04.l.lo = N3.frac (2122124398653) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2122124398653 : Int) * 1099511627776 = (2122124398653 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.lo) = q11EdgeS002G033082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082F04.l.hi = N3.frac (530531099673) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (530531099673 : Int) * 274877906944 = (530531099673 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F04LogValue.hi) = q11EdgeS002G033082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082F04.a.lo = N3.frac (1695451812757) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695451812757 : Int) * 1099511627776 = (1695451812757 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082F04AtanValue.lo = q11EdgeS002G033082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082F04.a.hi = N3.frac (1695451812759) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695451812759 : Int) * 1099511627776 = (1695451812759 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082F04AtanValue.hi = q11EdgeS002G033082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082F04_exact : edge (q11EdgeS002G033082X + frequencyEdge 4) q11EdgeS002G033082Y = q11EdgeS002G033082F04 := by
  rw [q11EdgeS002G033082F04U_exact]
  exact q11EdgeS002G033082F04AtU_exact

end Li2Lean.P0.Q11Data
end
