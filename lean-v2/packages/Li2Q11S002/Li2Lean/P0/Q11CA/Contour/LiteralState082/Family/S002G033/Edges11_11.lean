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
def q11EdgeS002G033082F02U : Rat := ((93923527433699401 : Rat) / 19218764272370000)
def q11EdgeS002G033082F02LogArgument : Rat := ((8836160180580781656348325404321301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082F02AtanArgument : Rat := ((93923527433699401 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082F02U_exact : q11EdgeS002G033082X + frequencyEdge 2 = q11EdgeS002G033082F02U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 2 + (5 : Int) * 19218764272370000) * (19218764272370000 : Int) = (93923527433699401 : Int) * 19218764272370000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G033082X + frequencyEdge 2) = N3.frac (93923527433699401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082F02U = N3.frac (93923527433699401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93923527433699401 : Int) * 19218764272370000 = (93923527433699401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X + frequencyEdge 2) = q11EdgeS002G033082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082F02LogArgument_exact : q11EdgeS002G033082F02U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082F02LogArgument := by
  have hBridge1 : q11EdgeS002G033082F02U = N3.frac (93923527433699401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93923527433699401 : Int) * (93923527433699401 : Int) * (369360900156925575545416900000000 : Int) = (8821629005588883987509824427758801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082F02U * q11EdgeS002G033082F02U) = N3.frac (8821629005588883987509824427758801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02U ^ 2) = (q11EdgeS002G033082F02U * q11EdgeS002G033082F02U) := pow_two q11EdgeS002G033082F02U
  have hBridge8 : (q11EdgeS002G033082F02U ^ 2) = N3.frac (8821629005588883987509824427758801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8821629005588883987509824427758801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (8836160180580781656348325404321301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082F02U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (8836160180580781656348325404321301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082F02LogArgument = N3.frac (8836160180580781656348325404321301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8836160180580781656348325404321301 : Int) * 369360900156925575545416900000000 = (8836160180580781656348325404321301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082F02U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082F02AtanArgument_exact : q11EdgeS002G033082F02U / q11EdgeS002G033082Y = q11EdgeS002G033082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G033082F02U = N3.frac (93923527433699401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93923527433699401 : Int) * 15375011417896 * (3811977832031250 : Int) = (93923527433699401 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082F02U / q11EdgeS002G033082Y) = N3.frac (93923527433699401) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082F02AtanArgument = N3.frac (93923527433699401) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93923527433699401 : Int) * 3811977832031250 = (93923527433699401 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082F02U / q11EdgeS002G033082Y) = q11EdgeS002G033082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082F02LogK : Int := 5
def q11EdgeS002G033082F02LogDown : Rat := ((821982380521 : Rat) / 1099511627776)
def q11EdgeS002G033082F02LogUp : Rat := ((410991190261 : Rat) / 549755813888)
def q11EdgeS002G033082F02LogY : Rat := ((-277529247255 : Rat) / 1921494008297)
theorem q11EdgeS002G033082F02LogK_exact : logRed q11EdgeS002G033082F02LogArgument = q11EdgeS002G033082F02LogK := by
  have hBridge1 : q11EdgeS002G033082F02LogArgument = N3.frac (8836160180580781656348325404321301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-180934220507752994795110967631299 : Int) * 8836160180580781656348325404321301 + (4328459655247167871683532526614203 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082F02LogArgument.num = (8836160180580781656348325404321301 : Int) ∧ q11EdgeS002G033082F02LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-180934220507752994795110967631299) (4328459655247167871683532526614203) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 112 ≤ 8836160180580781656348325404321301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8836160180580781656348325404321301 : Nat) < 2 ^ (112 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8836160180580781656348325404321301 = 112 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5909774402510809208726670400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8836160180580781656348325404321301 : Int) * 1 * (5909774402510809208726670400000000 : Int) = (8836160180580781656348325404321301 : Int) * 369360900156925575545416900000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082F02LogArgument / pow2z (4 : Int)) = N3.frac (8836160180580781656348325404321301) (5909774402510809208726670400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (5909774402510809208726670400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5909774402510809208726670399999999 rfl
  have hInt41 : (4 : Int) * 5909774402510809208726670400000000 < (8836160180580781656348325404321301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2869382931699108134138294612963902 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G033082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (112 : Int) - 108 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G033082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8836160180580781656348325404321301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G033082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G033082F02LogDown_exact : rdn (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK) = q11EdgeS002G033082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogArgument = N3.frac (8836160180580781656348325404321301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11819548805021618417453340800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8836160180580781656348325404321301 : Int) * 1 * (11819548805021618417453340800000000 : Int) = (8836160180580781656348325404321301 : Int) * 369360900156925575545416900000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK) = N3.frac (8836160180580781656348325404321301) (11819548805021618417453340800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11819548805021618417453340800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821982380521 : Int) * 11819548805021618417453340800000000 ≤ (8836160180580781656348325404321301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4038558387594904128752450220056576 rfl
  have hInt18 : (8836160180580781656348325404321301 : Int) * 1099511627776 < ((821982380521 : Int)+1) * 11819548805021618417453340800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7780990417426714288700890579943423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK)) = N3.frac (821982380521) 1099511627776 := root129_rdn_cert (821982380521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F02LogDown = N3.frac (821982380521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821982380521 : Int) * 1099511627776 = (821982380521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK)) = q11EdgeS002G033082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F02LogUp_exact : rup (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK) = q11EdgeS002G033082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogArgument = N3.frac (8836160180580781656348325404321301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11819548805021618417453340800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8836160180580781656348325404321301 : Int) * 1 * (11819548805021618417453340800000000 : Int) = (8836160180580781656348325404321301 : Int) * 369360900156925575545416900000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK) = N3.frac (8836160180580781656348325404321301) (11819548805021618417453340800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11819548805021618417453340800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821982380522 : Int)-1) * 11819548805021618417453340800000000 < (8836160180580781656348325404321301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4038558387594904128752450220056575 rfl
  have hInt18 : (8836160180580781656348325404321301 : Int) * 1099511627776 ≤ (821982380522 : Int) * 11819548805021618417453340800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7780990417426714288700890579943424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK)) = N3.frac (821982380522) 1099511627776 := root129_rup_cert (821982380522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F02LogUp = N3.frac (410991190261) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821982380522 : Int) * 549755813888 = (410991190261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082F02LogArgument / pow2z q11EdgeS002G033082F02LogK)) = q11EdgeS002G033082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F02LogY_exact : logCoordinate q11EdgeS002G033082F02LogDown = q11EdgeS002G033082F02LogY := by
  have hBridge1 : q11EdgeS002G033082F02LogDown = N3.frac (821982380521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((821982380521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277529247255 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082F02LogDown - (1 : Rat)) = N3.frac (-277529247255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((821982380521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1921494008297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082F02LogDown + (1 : Rat)) = N3.frac (1921494008297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277529247255 : Int) * 1099511627776 * (1921494008297 : Int) = (-277529247255 : Int) * 1099511627776 * (1921494008297 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082F02LogDown - (1 : Rat)) / (q11EdgeS002G033082F02LogDown + (1 : Rat))) = N3.frac (-277529247255) (1921494008297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082F02LogDown = ((q11EdgeS002G033082F02LogDown - (1 : Rat)) / (q11EdgeS002G033082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082F02LogDown = N3.frac (-277529247255) (1921494008297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt23 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277529247255 : Int) * 1921494008297 = (-277529247255 : Int) * 1921494008297 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082F02LogDown = q11EdgeS002G033082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082F02LogH0 : Rat := ((53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748 : Rat) / 52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773)
def q11EdgeS002G033082F02LogH1 : Rat := ((14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717 : Rat) / 42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791)
def q11EdgeS002G033082F02LogH2 : Rat := ((3934175830807430944921231685112007276355598006696419452312375510023773722208 : Rat) / 19377374681935011281309577944837134256931010384742714598009640259083540991665)
def q11EdgeS002G033082F02LogH3 : Rat := ((152425349252866822927353499294184711439209326016791 : Rat) / 1049655687758983616538479650741863307088425983603437)
def q11EdgeS002G033082F02LogH4 : Rat := ((41306733810871328878557524 : Rat) / 365521783168205878979180691)
def q11EdgeS002G033082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F02LogP1 : Rat := ((77022483081926925035025 : Rat) / 3692139223921271504840209)
def q11EdgeS002G033082F02LogP2 : Rat := ((5932462900105719388216995979844606097476750625 : Rat) / 13631892048817969045954281178465757234914623163681)
def q11EdgeS002G033082F02LogP3 : Rat := ((456933023357551913071742250634352050722930207505879641262201315640625 : Rat) / 50330843329701328003401501155421127940080546453877180774051013659957249329)
def q11EdgeS002G033082F02LogP4 : Rat := ((35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625 : Rat) / 185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761)
def q11EdgeS002G033082F02LogP5 : Rat := ((2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625 : Rat) / 686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049)
def q11EdgeS002G033082F02LogP6 : Rat := ((208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625 : Rat) / 2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241)
theorem q11EdgeS002G033082F02LogH6_exact : hsum (q11EdgeS002G033082F02LogY ^ 2) 6 0 = q11EdgeS002G033082F02LogH6 := by
  have hBridge1 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt2 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge6 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge8 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082F02LogH5_exact : hsum (q11EdgeS002G033082F02LogY ^ 2) 5 1 = q11EdgeS002G033082F02LogH5 := by
  have hBridge1 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt2 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge6 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge8 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77022483081926925035025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3692139223921271504840209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH6)) = q11EdgeS002G033082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 5 0 q11EdgeS002G033082F02LogH6 q11EdgeS002G033082F02LogH5 q11EdgeS002G033082F02LogH6_exact hBridge32
theorem q11EdgeS002G033082F02LogH4_exact : hsum (q11EdgeS002G033082F02LogY ^ 2) 4 2 = q11EdgeS002G033082F02LogH4 := by
  have hBridge1 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt2 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge6 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge8 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogH4 = N3.frac (41306733810871328878557524) (365521783168205878979180691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40613531463133986553242299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77022483081926925035025 : Int) * (1 : Int) * (40613531463133986553242299 : Int) = (77022483081926925035025 : Int) * 3692139223921271504840209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH5) = N3.frac (77022483081926925035025) (40613531463133986553242299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40613531463133986553242299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365521783168205878979180691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40613531463133986553242299 + (77022483081926925035025 : Int) * 9) * (365521783168205878979180691 : Int) = (41306733810871328878557524 : Int) * 9 * 40613531463133986553242299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH5)) = N3.frac (41306733810871328878557524) (365521783168205878979180691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365521783168205878979180691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365521783168205878979180691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41306733810871328878557524 : Int) * 365521783168205878979180691 = (41306733810871328878557524 : Int) * 365521783168205878979180691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH5)) = q11EdgeS002G033082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 4 1 q11EdgeS002G033082F02LogH5 q11EdgeS002G033082F02LogH4 q11EdgeS002G033082F02LogH5_exact hBridge32
theorem q11EdgeS002G033082F02LogH3_exact : hsum (q11EdgeS002G033082F02LogY ^ 2) 3 3 = q11EdgeS002G033082F02LogH3 := by
  have hBridge1 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt2 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge6 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge8 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogH3 = N3.frac (152425349252866822927353499294184711439209326016791) (1049655687758983616538479650741863307088425983603437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F02LogH4 = N3.frac (41306733810871328878557524) (365521783168205878979180691) := rfl
  have hInt19 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365521783168205878979180691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149950812536997659505497092963123329584060854800491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77022483081926925035025 : Int) * (41306733810871328878557524 : Int) * (149950812536997659505497092963123329584060854800491 : Int) = (353505245124166203122343761580197407878353030900 : Int) * 3692139223921271504840209 * 365521783168205878979180691 := rfl
  have hBridge23 : ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH4) = N3.frac (353505245124166203122343761580197407878353030900) (149950812536997659505497092963123329584060854800491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149950812536997659505497092963123329584060854800491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1049655687758983616538479650741863307088425983603437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149950812536997659505497092963123329584060854800491 + (353505245124166203122343761580197407878353030900 : Int) * 7) * (1049655687758983616538479650741863307088425983603437 : Int) = (152425349252866822927353499294184711439209326016791 : Int) * 7 * 149950812536997659505497092963123329584060854800491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH4)) = N3.frac (152425349252866822927353499294184711439209326016791) (1049655687758983616538479650741863307088425983603437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1049655687758983616538479650741863307088425983603437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1049655687758983616538479650741863307088425983603437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152425349252866822927353499294184711439209326016791 : Int) * 1049655687758983616538479650741863307088425983603437 = (152425349252866822927353499294184711439209326016791 : Int) * 1049655687758983616538479650741863307088425983603437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH4)) = q11EdgeS002G033082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 3 2 q11EdgeS002G033082F02LogH4 q11EdgeS002G033082F02LogH3 q11EdgeS002G033082F02LogH4_exact hBridge32
theorem q11EdgeS002G033082F02LogH2_exact : hsum (q11EdgeS002G033082F02LogY ^ 2) 2 4 = q11EdgeS002G033082F02LogH2 := by
  have hBridge1 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt2 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge6 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge8 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogH2 = N3.frac (3934175830807430944921231685112007276355598006696419452312375510023773722208) (19377374681935011281309577944837134256931010384742714598009640259083540991665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F02LogH3 = N3.frac (152425349252866822927353499294184711439209326016791) (1049655687758983616538479650741863307088425983603437) := rfl
  have hInt19 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1049655687758983616538479650741863307088425983603437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3875474936387002256261915588967426851386202076948542919601928051816708198333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77022483081926925035025 : Int) * (152425349252866822927353499294184711439209326016791 : Int) * (3875474936387002256261915588967426851386202076948542919601928051816708198333 : Int) = (11740178884085737731863219228916084993879185949575306542089491641413104775 : Int) * 3692139223921271504840209 * 1049655687758983616538479650741863307088425983603437 := rfl
  have hBridge23 : ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH3) = N3.frac (11740178884085737731863219228916084993879185949575306542089491641413104775) (3875474936387002256261915588967426851386202076948542919601928051816708198333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3875474936387002256261915588967426851386202076948542919601928051816708198333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19377374681935011281309577944837134256931010384742714598009640259083540991665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3875474936387002256261915588967426851386202076948542919601928051816708198333 + (11740178884085737731863219228916084993879185949575306542089491641413104775 : Int) * 5) * (19377374681935011281309577944837134256931010384742714598009640259083540991665 : Int) = (3934175830807430944921231685112007276355598006696419452312375510023773722208 : Int) * 5 * 3875474936387002256261915588967426851386202076948542919601928051816708198333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH3)) = N3.frac (3934175830807430944921231685112007276355598006696419452312375510023773722208) (19377374681935011281309577944837134256931010384742714598009640259083540991665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19377374681935011281309577944837134256931010384742714598009640259083540991665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19377374681935011281309577944837134256931010384742714598009640259083540991665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3934175830807430944921231685112007276355598006696419452312375510023773722208 : Int) * 19377374681935011281309577944837134256931010384742714598009640259083540991665 = (3934175830807430944921231685112007276355598006696419452312375510023773722208 : Int) * 19377374681935011281309577944837134256931010384742714598009640259083540991665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH3)) = q11EdgeS002G033082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 2 3 q11EdgeS002G033082F02LogH3 q11EdgeS002G033082F02LogH2 q11EdgeS002G033082F02LogH3_exact hBridge32
theorem q11EdgeS002G033082F02LogH1_exact : hsum (q11EdgeS002G033082F02LogY ^ 2) 1 5 = q11EdgeS002G033082F02LogH1 := by
  have hBridge1 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt2 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge6 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge8 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogH1 = N3.frac (14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717) (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F02LogH2 = N3.frac (3934175830807430944921231685112007276355598006696419452312375510023773722208) (19377374681935011281309577944837134256931010384742714598009640259083540991665) := rfl
  have hInt19 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19377374681935011281309577944837134256931010384742714598009640259083540991665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14308793023958245564349882722646377918687023586783063085815871433557522381343717575955237781445171597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77022483081926925035025 : Int) * (3934175830807430944921231685112007276355598006696419452312375510023773722208 : Int) * (14308793023958245564349882722646377918687023586783063085815871433557522381343717575955237781445171597 : Int) = (60603998273938230918807419349374416311727305185219251901144225566620319482681562531777665004067040 : Int) * 3692139223921271504840209 * 19377374681935011281309577944837134256931010384742714598009640259083540991665 := rfl
  have hBridge23 : ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH2) = N3.frac (60603998273938230918807419349374416311727305185219251901144225566620319482681562531777665004067040) (14308793023958245564349882722646377918687023586783063085815871433557522381343717575955237781445171597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14308793023958245564349882722646377918687023586783063085815871433557522381343717575955237781445171597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14308793023958245564349882722646377918687023586783063085815871433557522381343717575955237781445171597 + (60603998273938230918807419349374416311727305185219251901144225566620319482681562531777665004067040 : Int) * 3) * (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 : Int) = (14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717 : Int) * 3 * 14308793023958245564349882722646377918687023586783063085815871433557522381343717575955237781445171597 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH2)) = N3.frac (14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717) (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717 : Int) * 42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 = (14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717 : Int) * 42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH2)) = q11EdgeS002G033082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 1 4 q11EdgeS002G033082F02LogH2 q11EdgeS002G033082F02LogH1 q11EdgeS002G033082F02LogH2_exact hBridge32
theorem q11EdgeS002G033082F02LogH0_exact : hsum (q11EdgeS002G033082F02LogY ^ 2) 0 6 = q11EdgeS002G033082F02LogH0 := by
  have hBridge1 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt2 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge6 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge8 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F02LogH0 = N3.frac (53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748) (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F02LogH1 = N3.frac (14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717) (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791) := rfl
  have hInt19 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77022483081926925035025 : Int) * (14490605018780060257106304980694501167622205502338720841519304110257383339791762263550570776457372717 : Int) * (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) = (372034126635290860992565677843519373354098216915804116059441916567544015093685411507166477109976369770223330909374901470975 : Int) * 3692139223921271504840209 * 42926379071874736693049648167939133756061070760349189257447614300672567144031152727865713344335514791 := rfl
  have hBridge23 : ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH1) = N3.frac (372034126635290860992565677843519373354098216915804116059441916567544015093685411507166477109976369770223330909374901470975) (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 + (372034126635290860992565677843519373354098216915804116059441916567544015093685411507166477109976369770223330909374901470975 : Int) * 1) * (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) = (53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748 : Int) * 1 * 52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH1)) = N3.frac (53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748) (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748 : Int) * 52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 = (53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748 : Int) * 52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F02LogY ^ 2) * q11EdgeS002G033082F02LogH1)) = q11EdgeS002G033082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 0 5 q11EdgeS002G033082F02LogH1 q11EdgeS002G033082F02LogH0 q11EdgeS002G033082F02LogH1_exact hBridge32
theorem q11EdgeS002G033082F02LogP0_exact : (q11EdgeS002G033082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F02LogP0 := by
  have hBridge1 : q11EdgeS002G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082F02LogP1_exact : (q11EdgeS002G033082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F02LogP1 := by
  have hBridge1 : q11EdgeS002G033082F02LogP1 = N3.frac (77022483081926925035025) (3692139223921271504840209) := rfl
  have hBridge2 : q11EdgeS002G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt4 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge8 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge10 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77022483081926925035025 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1 * 3692139223921271504840209 := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogP0 * (q11EdgeS002G033082F02LogY ^ 2)) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77022483081926925035025 : Int) * 3692139223921271504840209 = (77022483081926925035025 : Int) * 3692139223921271504840209 := rfl
  have hBridge19 : (q11EdgeS002G033082F02LogP0 * (q11EdgeS002G033082F02LogY ^ 2)) = q11EdgeS002G033082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 0 q11EdgeS002G033082F02LogP0 q11EdgeS002G033082F02LogP1 q11EdgeS002G033082F02LogP0_exact hBridge19
theorem q11EdgeS002G033082F02LogP2_exact : (q11EdgeS002G033082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F02LogP2 := by
  have hBridge1 : q11EdgeS002G033082F02LogP2 = N3.frac (5932462900105719388216995979844606097476750625) (13631892048817969045954281178465757234914623163681) := rfl
  have hBridge2 : q11EdgeS002G033082F02LogP1 = N3.frac (77022483081926925035025) (3692139223921271504840209) := rfl
  have hBridge3 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt4 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge8 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge10 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge9.trans hBridge8
  have hInt11 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13631892048817969045954281178465757234914623163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77022483081926925035025 : Int) * (77022483081926925035025 : Int) * (13631892048817969045954281178465757234914623163681 : Int) = (5932462900105719388216995979844606097476750625 : Int) * 3692139223921271504840209 * 3692139223921271504840209 := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogP1 * (q11EdgeS002G033082F02LogY ^ 2)) = N3.frac (5932462900105719388216995979844606097476750625) (13631892048817969045954281178465757234914623163681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13631892048817969045954281178465757234914623163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13631892048817969045954281178465757234914623163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5932462900105719388216995979844606097476750625 : Int) * 13631892048817969045954281178465757234914623163681 = (5932462900105719388216995979844606097476750625 : Int) * 13631892048817969045954281178465757234914623163681 := rfl
  have hBridge19 : (q11EdgeS002G033082F02LogP1 * (q11EdgeS002G033082F02LogY ^ 2)) = q11EdgeS002G033082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 1 q11EdgeS002G033082F02LogP1 q11EdgeS002G033082F02LogP2 q11EdgeS002G033082F02LogP1_exact hBridge19
theorem q11EdgeS002G033082F02LogP3_exact : (q11EdgeS002G033082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F02LogP3 := by
  have hBridge1 : q11EdgeS002G033082F02LogP3 = N3.frac (456933023357551913071742250634352050722930207505879641262201315640625) (50330843329701328003401501155421127940080546453877180774051013659957249329) := rfl
  have hBridge2 : q11EdgeS002G033082F02LogP2 = N3.frac (5932462900105719388216995979844606097476750625) (13631892048817969045954281178465757234914623163681) := rfl
  have hBridge3 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt4 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge8 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge10 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge9.trans hBridge8
  have hInt11 : (13631892048817969045954281178465757234914623163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50330843329701328003401501155421127940080546453877180774051013659957249329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5932462900105719388216995979844606097476750625 : Int) * (77022483081926925035025 : Int) * (50330843329701328003401501155421127940080546453877180774051013659957249329 : Int) = (456933023357551913071742250634352050722930207505879641262201315640625 : Int) * 13631892048817969045954281178465757234914623163681 * 3692139223921271504840209 := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogP2 * (q11EdgeS002G033082F02LogY ^ 2)) = N3.frac (456933023357551913071742250634352050722930207505879641262201315640625) (50330843329701328003401501155421127940080546453877180774051013659957249329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50330843329701328003401501155421127940080546453877180774051013659957249329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50330843329701328003401501155421127940080546453877180774051013659957249329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (456933023357551913071742250634352050722930207505879641262201315640625 : Int) * 50330843329701328003401501155421127940080546453877180774051013659957249329 = (456933023357551913071742250634352050722930207505879641262201315640625 : Int) * 50330843329701328003401501155421127940080546453877180774051013659957249329 := rfl
  have hBridge19 : (q11EdgeS002G033082F02LogP2 * (q11EdgeS002G033082F02LogY ^ 2)) = q11EdgeS002G033082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 2 q11EdgeS002G033082F02LogP2 q11EdgeS002G033082F02LogP3 q11EdgeS002G033082F02LogP2_exact hBridge19
theorem q11EdgeS002G033082F02LogP4_exact : (q11EdgeS002G033082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F02LogP4 := by
  have hBridge1 : q11EdgeS002G033082F02LogP4 = N3.frac (35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625) (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761) := rfl
  have hBridge2 : q11EdgeS002G033082F02LogP3 = N3.frac (456933023357551913071742250634352050722930207505879641262201315640625) (50330843329701328003401501155421127940080546453877180774051013659957249329) := rfl
  have hBridge3 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt4 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge8 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge10 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge9.trans hBridge8
  have hInt11 : (50330843329701328003401501155421127940080546453877180774051013659957249329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456933023357551913071742250634352050722930207505879641262201315640625 : Int) * (77022483081926925035025 : Int) * (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 : Int) = (35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625 : Int) * 50330843329701328003401501155421127940080546453877180774051013659957249329 * 3692139223921271504840209 := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogP3 * (q11EdgeS002G033082F02LogY ^ 2)) = N3.frac (35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625) (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625 : Int) * 185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 = (35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625 : Int) * 185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 := rfl
  have hBridge19 : (q11EdgeS002G033082F02LogP3 * (q11EdgeS002G033082F02LogY ^ 2)) = q11EdgeS002G033082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 3 q11EdgeS002G033082F02LogP3 q11EdgeS002G033082F02LogP4 q11EdgeS002G033082F02LogP3_exact hBridge19
theorem q11EdgeS002G033082F02LogP5_exact : (q11EdgeS002G033082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F02LogP5 := by
  have hBridge1 : q11EdgeS002G033082F02LogP5 = N3.frac (2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625) (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049) := rfl
  have hBridge2 : q11EdgeS002G033082F02LogP4 = N3.frac (35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625) (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761) := rfl
  have hBridge3 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt4 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge8 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge10 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge9.trans hBridge8
  have hInt11 : (185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35194116061130762696827228188799522785211564829449966536303268323116380128474412408437890625 : Int) * (77022483081926925035025 : Int) * (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 : Int) = (2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625 : Int) * 185828480830626565770777697696706206736195111516663156958647680955292498459009319168249841317469761 * 3692139223921271504840209 := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogP4 * (q11EdgeS002G033082F02LogY ^ 2)) = N3.frac (2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625) (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625 : Int) * 686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 = (2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625 : Int) * 686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 := rfl
  have hBridge19 : (q11EdgeS002G033082F02LogP4 * (q11EdgeS002G033082F02LogY ^ 2)) = q11EdgeS002G033082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 4 q11EdgeS002G033082F02LogP4 q11EdgeS002G033082F02LogP5 q11EdgeS002G033082F02LogP4_exact hBridge19
theorem q11EdgeS002G033082F02LogP6_exact : (q11EdgeS002G033082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F02LogP6 := by
  have hBridge1 : q11EdgeS002G033082F02LogP6 = N3.frac (208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625) (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241) := rfl
  have hBridge2 : q11EdgeS002G033082F02LogP5 = N3.frac (2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625) (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049) := rfl
  have hBridge3 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hInt4 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge8 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge10 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge9.trans hBridge8
  have hInt11 : (686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2710738208901816838807638662805799059370108414052230213360007625085382614563811659738061251024898601998115244140625 : Int) * (77022483081926925035025 : Int) * (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 : Int) = (208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625 : Int) * 686104622996458447325078832439864948804654006541572286766044238018010992283038251206635528049651421111878442114500494420049 * 3692139223921271504840209 := rfl
  have hBridge15 : (q11EdgeS002G033082F02LogP5 * (q11EdgeS002G033082F02LogY ^ 2)) = N3.frac (208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625) (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625 : Int) * 2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 = (208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625 : Int) * 2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 := rfl
  have hBridge19 : (q11EdgeS002G033082F02LogP5 * (q11EdgeS002G033082F02LogY ^ 2)) = q11EdgeS002G033082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02LogY ^ 2) 5 q11EdgeS002G033082F02LogP5 q11EdgeS002G033082F02LogP6 q11EdgeS002G033082F02LogP5_exact hBridge19
def q11EdgeS002G033082F02LogPositive : QI := ⟨((3490766324503 : Rat) / 1099511627776), ((3490766324559 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082F02LogPositive_exact : logPos q11EdgeS002G033082F02LogArgument q11EdgeS002G033082F02LogK = q11EdgeS002G033082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082F02LogArgument q11EdgeS002G033082F02LogK q11EdgeS002G033082F02LogDown q11EdgeS002G033082F02LogUp q11EdgeS002G033082F02LogY q11EdgeS002G033082F02LogH0 q11EdgeS002G033082F02LogP6 q11EdgeS002G033082F02LogPositive
    q11EdgeS002G033082F02LogDown_exact q11EdgeS002G033082F02LogUp_exact q11EdgeS002G033082F02LogY_exact q11EdgeS002G033082F02LogH0_exact q11EdgeS002G033082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F02LogDown = N3.frac (821982380521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082F02LogUp = N3.frac (410991190261) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082F02LogY = N3.frac (-277529247255) (1921494008297) := rfl
  have hBridge7 : q11EdgeS002G033082F02LogH0 = N3.frac (53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748) (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773) := rfl
  have hBridge8 : q11EdgeS002G033082F02LogP6 = N3.frac (208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625) (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (821982380521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821982380520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1921494008297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921494008296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277529247255 : Int) * 1 < (0 : Int) * 1921494008297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277529247254 rfl
  have hBridge16 : q11EdgeS002G033082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082F02LogY) = N3.frac (277529247255) (1921494008297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277529247255) (1921494008297))
  have hInt18 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277529247255 : Int) * (53202090097362591305023635775713120431312456720616870197044848243954390420887630754418102136933135795384863373725912971814748 : Int) * (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 : Int) = (-14765136017113729625679417736816950324129307045377565825039900258620370578061326792214043651608760111559856835131172371755387043747516740 : Int) * 1921494008297 * 52830055970727300444031070097869601057958358503701066080985406327386846405793945342910935659823159425614640042816538070343773 := rfl
  have hBridge22 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0) = N3.frac (-14765136017113729625679417736816950324129307045377565825039900258620370578061326792214043651608760111559856835131172371755387043747516740) (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14765136017113729625679417736816950324129307045377565825039900258620370578061326792214043651608760111559856835131172371755387043747516740 : Int) * (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 : Int) = (-29530272034227459251358835473633900648258614090755131650079800517240741156122653584428087303217520223119713670262344743510774087495033480 : Int) * 1 * 101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) = N3.frac (-29530272034227459251358835473633900648258614090755131650079800517240741156122653584428087303217520223119713670262344743510774087495033480) (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4867516689876151686264944542472896897433670616482681614514078600270265772205303477889709710446658013286714976792125881900674545553087781588735213143609328149577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277529247255 : Int) * (208787787834673082166452175459619027285778699296353394054971618157867961901469263105665438796607152289572233639513649954924660254150390625 : Int) * (4867516689876151686264944542472896897433670616482681614514078600270265772205303477889709710446658013286714976792125881900674545553087781588735213143609328149577 : Int) = (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375 : Int) * 1921494008297 * 2533193790278940661964374528442181674753545554163850707635105433075406945834154074019348152171240917079069249129629508014148635155611495899870950241 := rfl
  have hBridge32 : ((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) = N3.frac (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375) (4867516689876151686264944542472896897433670616482681614514078600270265772205303477889709710446658013286714976792125881900674545553087781588735213143609328149577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1921494008297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277529247255 : Int) * (-277529247255 : Int) * (3692139223921271504840209 : Int) = (77022483081926925035025 : Int) * 1921494008297 * 1921494008297 := rfl
  have hBridge37 : (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) = N3.frac (77022483081926925035025) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082F02LogY ^ 2) = (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogY) := pow_two q11EdgeS002G033082F02LogY
  have hBridge39 : (q11EdgeS002G033082F02LogY ^ 2) = N3.frac (77022483081926925035025) (3692139223921271504840209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3692139223921271504840209 - (77022483081926925035025 : Int) * 1) * (3692139223921271504840209 : Int) = (3615116740839344579805184 : Int) * 1 * 3692139223921271504840209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2)) = N3.frac (3615116740839344579805184) (3692139223921271504840209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4867516689876151686264944542472896897433670616482681614514078600270265772205303477889709710446658013286714976792125881900674545553087781588735213143609328149577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3692139223921271504840209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4765974413391028244738473888609720899604512450800467148616013020811669941225240883193469926161378872439012355767138634739380880444000749791134502736764445130752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3615116740839344579805184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375 : Int) * 3692139223921271504840209 * (4765974413391028244738473888609720899604512450800467148616013020811669941225240883193469926161378872439012355767138634739380880444000749791134502736764445130752 : Int) = (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375 : Int) * 4867516689876151686264944542472896897433670616482681614514078600270265772205303477889709710446658013286714976792125881900674545553087781588735213143609328149577 * (3615116740839344579805184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))) = N3.frac (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375) (4765974413391028244738473888609720899604512450800467148616013020811669941225240883193469926161378872439012355767138634739380880444000749791134502736764445130752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4765974413391028244738473888609720899604512450800467148616013020811669941225240883193469926161378872439012355767138634739380880444000749791134502736764445130752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375 : Int) * (2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 : Int) = (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375 : Int) * 1 * 4765974413391028244738473888609720899604512450800467148616013020811669941225240883193469926161378872439012355767138634739380880444000749791134502736764445130752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2)))) = N3.frac (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375) (2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G033082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G033082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G033082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((410991190261 : Int) * 1099511627776 - (821982380521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G033082F02LogUp - q11EdgeS002G033082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821982380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (821982380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (821982380521 : Int) = (1 : Int) * 1099511627776 * (821982380521 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082F02LogUp - q11EdgeS002G033082F02LogDown) / q11EdgeS002G033082F02LogDown) = N3.frac (1) (821982380521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29530272034227459251358835473633900648258614090755131650079800517240741156122653584428087303217520223119713670262344743510774087495033480 : Int) * 2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 - (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375 : Int) * 101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581) * (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) = (-53377690400699550594400405350374591415638520511676528977933260022984654910181776008756421600393690110595613422573578454878148283930635858723996249142028320577035 : Int) * 101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 * 2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) = N3.frac (-53377690400699550594400405350374591415638520511676528977933260022984654910181776008756421600393690110595613422573578454878148283930635858723996249142028320577035) (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53377690400699550594400405350374591415638520511676528977933260022984654910181776008756421600393690110595613422573578454878148283930635858723996249142028320577035 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952) * (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 : Int) = (55556320390452892048769838107099730856868044252601132138278166511506045544009904610804511962043512206978474781388209390888812299848888237024571595083469332599125386937816159717 : Int) * 183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) + ((q11EdgeS002G033082F02LogK : Rat) * L2.lo)) = N3.frac (55556320390452892048769838107099730856868044252601132138278166511506045544009904610804511962043512206978474781388209390888812299848888237024571595083469332599125386937816159717) (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29530272034227459251358835473633900648258614090755131650079800517240741156122653584428087303217520223119713670262344743510774087495033480 : Int) * 2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 + (57944717593793466882666236869265252291697468182229955618540665277742385222195783068234872755091656022874131787923212296287805640570974899720458984375 : Int) * 101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581) * (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) = (-53377690391776064084956211450443990937771671658755118877869846857729392457409448684538271007885519706311498395050962159537973590302313790076066114585077636983285 : Int) * 101512636005747657828527448790761639817284718092591076773424717619571777345983295841603669914868275066914730908756389438185954126504284581 * 2382987206695514122369236944304860449802256225400233574308006510405834970612620441596734963080689436219506177883569317369690440222000374895567251368382222565376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) = N3.frac (-53377690391776064084956211450443990937771671658755118877869846857729392457409448684538271007885519706311498395050962159537973590302313790076066114585077636983285) (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821982380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53377690391776064084956211450443990937771671658755118877869846857729392457409448684538271007885519706311498395050962159537973590302313790076066114585077636983285 : Int) * 821982380521 + (1 : Int) * 183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952) * (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) = (-53377690391552835437647187062142103568353618031902475406648978672312030862993271658886767938393305660370793962124072697330614075336272964967641334256490340739573 : Int) * 183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 * 821982380521 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) + ((q11EdgeS002G033082F02LogUp - q11EdgeS002G033082F02LogDown) / q11EdgeS002G033082F02LogDown)) = N3.frac (-53377690391552835437647187062142103568353618031902475406648978672312030862993271658886767938393305660370793962124072697330614075336272964967641334256490340739573) (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53377690391552835437647187062142103568353618031902475406648978672312030862993271658886767938393305660370793962124072697330614075336272964967641334256490340739573 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952) * (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 : Int) = (55556320391325190781305264090796693288241359940098406999085408904756674394307554648224393794708597362488381781094055337247687964281369724388738401721329451862989464675321801243 : Int) * 183490014915554587422431244711474254634773729355817985221716501301249292737171774002948592157213086588901975697034837437466163897094028866958678355365431137533952 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) + ((q11EdgeS002G033082F02LogUp - q11EdgeS002G033082F02LogDown) / q11EdgeS002G033082F02LogDown)) + ((q11EdgeS002G033082F02LogK : Rat) * L2.hi)) = N3.frac (55556320391325190781305264090796693288241359940098406999085408904756674394307554648224393794708597362488381781094055337247687964281369724388738401721329451862989464675321801243) (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490766324503 : Int) * 17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 ≤ (55556320390452892048769838107099730856868044252601132138278166511506045544009904610804511962043512206978474781388209390888812299848888237024571595083469332599125386937816159717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3706991772412337068864342312326166634209106010597799964753619191903843806319861861288258802977999075704575801051062758030994704273156839264187346101104000324093861075869499392 rfl
  have hInt115 : (55556320390452892048769838107099730856868044252601132138278166511506045544009904610804511962043512206978474781388209390888812299848888237024571595083469332599125386937816159717 : Int) * 1099511627776 < ((3490766324503 : Int)+1) * 17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13791979681784076679154994837434485396237302199757766558008345730166591978703996590836202576761102962574192328014912186795719229394410305793364834700805554875906138924130500607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) + ((q11EdgeS002G033082F02LogK : Rat) * L2.lo))) = N3.frac (3490766324503) 1099511627776 := root129_rdn_cert (3490766324503 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490766324559 : Int)-1) * 17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 < (55556320391325190781305264090796693288241359940098406999085408904756674394307554648224393794708597362488381781094055337247687964281369724388738401721329451862989464675321801243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366161108577455848014000301483327650101868211296550385638391604426490381129232013600710493679327511323358366561002857912995771317585121480238883200765433101925021311270125567 rfl
  have hInt119 : (55556320391325190781305264090796693288241359940098406999085408904756674394307554648224393794708597362488381781094055337247687964281369724388738401721329451862989464675321801243 : Int) * 1099511627776 ≤ (3490766324559 : Int) * 17498971454196413748019337149760652030446408210355566522761964922070435785023858452124461379739102038278768129065974944826713933667567145057552180801909555200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17132810345618957900005336848277324380344539999059016137123573317643945403894626438523750886059774526955409762504972086913718162349982023577313297601144122098074978688729874432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) + ((q11EdgeS002G033082F02LogUp - q11EdgeS002G033082F02LogDown) / q11EdgeS002G033082F02LogDown)) + ((q11EdgeS002G033082F02LogK : Rat) * L2.hi))) = N3.frac (3490766324559) 1099511627776 := root129_rup_cert (3490766324559 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082F02LogPositive.lo = N3.frac (3490766324503) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G033082F02LogPositive.hi = N3.frac (3490766324559) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490766324503 : Int) * 1099511627776 = (3490766324503 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) + ((q11EdgeS002G033082F02LogK : Rat) * L2.lo))) = q11EdgeS002G033082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490766324559 : Int) * 1099511627776 = (3490766324559 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082F02LogY * q11EdgeS002G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F02LogY) * q11EdgeS002G033082F02LogP6) / ((1 : Rat) - (q11EdgeS002G033082F02LogY ^ 2))))) + ((q11EdgeS002G033082F02LogUp - q11EdgeS002G033082F02LogDown) / q11EdgeS002G033082F02LogDown)) + ((q11EdgeS002G033082F02LogK : Rat) * L2.hi))) = q11EdgeS002G033082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082F02LogValue : QI := ⟨((3490766324503 : Rat) / 1099511627776), ((3490766324559 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082F02LogValue_exact : logI q11EdgeS002G033082F02LogArgument = q11EdgeS002G033082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082F02LogArgument q11EdgeS002G033082F02LogK q11EdgeS002G033082F02LogPositive q11EdgeS002G033082F02LogValue q11EdgeS002G033082F02LogK_exact q11EdgeS002G033082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F02LogArgument = N3.frac (8836160180580781656348325404321301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (8836160180580781656348325404321301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8836160180580781656348325404321300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F02LogPositive.lo = N3.frac (3490766324503) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G033082F02LogPositive.hi = N3.frac (3490766324559) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G033082F02LogValue.lo = N3.frac (3490766324503) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G033082F02LogValue.hi = N3.frac (3490766324559) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3490766324503 : Int) * 1099511627776 = (3490766324503 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G033082F02LogPositive.lo = q11EdgeS002G033082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3490766324559 : Int) * 1099511627776 = (3490766324559 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G033082F02LogPositive.hi = q11EdgeS002G033082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082F02AtanMagnitude : Rat := ((93923527433699401 : Rat) / 3811977832031250)
def q11EdgeS002G033082F02AtanReduced : Rat := ((3811977832031250 : Rat) / 93923527433699401)
def q11EdgeS002G033082F02AtanRatio : Rat := ((3811977832031250 : Rat) / 93923527433699401)
def q11EdgeS002G033082F02AtanDown : Rat := ((5578093777 : Rat) / 137438953472)
def q11EdgeS002G033082F02AtanUp : Rat := ((44624750217 : Rat) / 1099511627776)
def q11EdgeS002G033082F02AtanIndex : Nat := 0
theorem q11EdgeS002G033082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082F02AtanArgument = q11EdgeS002G033082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082F02AtanArgument = N3.frac (93923527433699401) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (93923527433699401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93923527433699401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082F02AtanMagnitude = N3.frac (93923527433699401) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93923527433699401 : Int) * 3811977832031250 = (93923527433699401 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082F02AtanArgument = q11EdgeS002G033082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082F02AtanMagnitude = q11EdgeS002G033082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G033082F02AtanMagnitude = N3.frac (93923527433699401) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (93923527433699401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90111549601668150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (93923527433699401 : Int) = (3811977832031250 : Int) * 1 * (93923527433699401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082F02AtanMagnitude) = N3.frac (3811977832031250) (93923527433699401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082F02AtanReduced = N3.frac (3811977832031250) (93923527433699401) := rfl
  have hInt14 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 93923527433699401 = (3811977832031250 : Int) * 93923527433699401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082F02AtanMagnitude) = q11EdgeS002G033082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082F02AtanIndex_exact : atIdx q11EdgeS002G033082F02AtanReduced = q11EdgeS002G033082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G033082F02AtanReduced = N3.frac (3811977832031250) (93923527433699401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (93923527433699401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93923527433699400 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3811977832031250 : Int) * 8 < (1 : Int) * 93923527433699401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63427704777449400 rfl
  have hBridge13 : q11EdgeS002G033082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082F02AtanIndex]
theorem q11EdgeS002G033082F02AtanRatio_exact : (q11EdgeS002G033082F02AtanReduced - (q11EdgeS002G033082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082F02AtanReduced * ((q11EdgeS002G033082F02AtanIndex : Rat) / 4)) = q11EdgeS002G033082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G033082F02AtanReduced = N3.frac (3811977832031250) (93923527433699401) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 1 - (0 : Int) * 93923527433699401) * (93923527433699401 : Int) = (3811977832031250 : Int) * 93923527433699401 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082F02AtanReduced - ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3811977832031250) (93923527433699401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 93923527433699401 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082F02AtanReduced * ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082F02AtanReduced * ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3811977832031250 : Int) * 1 * (93923527433699401 : Int) = (3811977832031250 : Int) * 93923527433699401 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F02AtanReduced - ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F02AtanReduced * ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3811977832031250) (93923527433699401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082F02AtanRatio = N3.frac (3811977832031250) (93923527433699401) := rfl
  have hInt35 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93923527433699401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3811977832031250 : Int) * 93923527433699401 = (3811977832031250 : Int) * 93923527433699401 := rfl
  have hBridge38 : ((q11EdgeS002G033082F02AtanReduced - ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F02AtanReduced * ((q11EdgeS002G033082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082F02AtanDown_exact : rdn q11EdgeS002G033082F02AtanRatio = q11EdgeS002G033082F02AtanDown := by
  have hBridge1 : q11EdgeS002G033082F02AtanRatio = N3.frac (3811977832031250) (93923527433699401) := rfl
  have hInt2 : 0 < (93923527433699401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44624750216 : Int) * 93923527433699401 ≤ (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8247929546179384 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 < ((44624750216 : Int)+1) * 93923527433699401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85675597887520016 rfl
  have hBridge5 : (rdn q11EdgeS002G033082F02AtanRatio) = N3.frac (44624750216) 1099511627776 := root129_rdn_cert (44624750216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44624750216 : Int) * 137438953472 = (5578093777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082F02AtanRatio) = q11EdgeS002G033082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082F02AtanUp_exact : rup q11EdgeS002G033082F02AtanRatio = q11EdgeS002G033082F02AtanUp := by
  have hBridge1 : q11EdgeS002G033082F02AtanRatio = N3.frac (3811977832031250) (93923527433699401) := rfl
  have hInt2 : 0 < (93923527433699401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44624750217 : Int)-1) * 93923527433699401 < (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8247929546179383 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 ≤ (44624750217 : Int) * 93923527433699401 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85675597887520017 rfl
  have hBridge5 : (rup q11EdgeS002G033082F02AtanRatio) = N3.frac (44624750217) 1099511627776 := root129_rup_cert (44624750217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F02AtanUp = N3.frac (44624750217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44624750217 : Int) * 1099511627776 = (44624750217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082F02AtanRatio) = q11EdgeS002G033082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082F02AtanH0 : Rat := ((8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G033082F02AtanH1 : Rat := ((146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G033082F02AtanH2 : Rat := ((4665322177948022595832142950998512495122886761834659882351664063388197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G033082F02AtanH3 : Rat := ((35279184777254166197157956102617510765861619455 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G033082F02AtanH4 : Rat := ((207504089074599334271063 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G033082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F02AtanP1 : Rat := ((31115130185006125729 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G033082F02AtanP2 : Rat := ((968151326429879339935626097254555781441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G033082F02AtanP3 : Rat := ((30124154560652057568595575513898118746798230949317490795489 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G033082F02AtanP4 : Rat := ((937316990867934782142158568297895857039413183524762568579654377419038160036481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G033082F02AtanP5 : Rat := ((29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G033082F02AtanP6 : Rat := ((907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G033082F02AtanH6_exact : hsum (-q11EdgeS002G033082F02AtanDown ^ 2) 6 0 = q11EdgeS002G033082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge8 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (-31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082F02AtanH5_exact : hsum (-q11EdgeS002G033082F02AtanDown ^ 2) 5 1 = q11EdgeS002G033082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge8 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (-31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-31115130185006125729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH6)) = q11EdgeS002G033082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F02AtanDown ^ 2) 5 0 q11EdgeS002G033082F02AtanH6 q11EdgeS002G033082F02AtanH5 q11EdgeS002G033082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_625aa02fed70c395 : q11EdgeS002G033082F02AtanH4 = N3.frac (207504089074599334271063) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanH4_exact : hsum (-q11EdgeS002G033082F02AtanDown ^ 2) 4 2 = q11EdgeS002G033082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge8 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (-31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F02AtanH4 = N3.frac (207504089074599334271063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_625aa02fed70c395
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31115130185006125729 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-31115130185006125729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH5) = N3.frac (-31115130185006125729) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-31115130185006125729 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207504089074599334271063 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH5)) = N3.frac (207504089074599334271063) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207504089074599334271063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207504089074599334271063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH5)) = q11EdgeS002G033082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F02AtanDown ^ 2) 4 1 q11EdgeS002G033082F02AtanH5 q11EdgeS002G033082F02AtanH4 q11EdgeS002G033082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed3ba43ebdc3d39d : q11EdgeS002G033082F02AtanH3 = N3.frac (35279184777254166197157956102617510765861619455) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanH3_exact : hsum (-q11EdgeS002G033082F02AtanDown ^ 2) 3 3 = q11EdgeS002G033082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge8 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (-31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F02AtanH3 = N3.frac (35279184777254166197157956102617510765861619455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ed3ba43ebdc3d39d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F02AtanH4 = N3.frac (207504089074599334271063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_625aa02fed70c395
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-31115130185006125729 : Int) * (207504089074599334271063 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-6456516745477265576374520179641979944479927 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH4) = N3.frac (-6456516745477265576374520179641979944479927) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-6456516745477265576374520179641979944479927 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35279184777254166197157956102617510765861619455 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH4)) = N3.frac (35279184777254166197157956102617510765861619455) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35279184777254166197157956102617510765861619455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35279184777254166197157956102617510765861619455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH4)) = q11EdgeS002G033082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F02AtanDown ^ 2) 3 2 q11EdgeS002G033082F02AtanH4 q11EdgeS002G033082F02AtanH3 q11EdgeS002G033082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a9a01e891f8ce31 : q11EdgeS002G033082F02AtanH2 = N3.frac (4665322177948022595832142950998512495122886761834659882351664063388197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanH2_exact : hsum (-q11EdgeS002G033082F02AtanDown ^ 2) 2 4 = q11EdgeS002G033082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge8 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (-31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F02AtanH2 = N3.frac (4665322177948022595832142950998512495122886761834659882351664063388197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6a9a01e891f8ce31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F02AtanH3 = N3.frac (35279184777254166197157956102617510765861619455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ed3ba43ebdc3d39d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31115130185006125729 : Int) * (35279184777254166197157956102617510765861619455 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1097716427165149718783482565527703816949701874098859999907282457695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH3) = N3.frac (-1097716427165149718783482565527703816949701874098859999907282457695) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1097716427165149718783482565527703816949701874098859999907282457695 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4665322177948022595832142950998512495122886761834659882351664063388197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH3)) = N3.frac (4665322177948022595832142950998512495122886761834659882351664063388197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4665322177948022595832142950998512495122886761834659882351664063388197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4665322177948022595832142950998512495122886761834659882351664063388197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH3)) = q11EdgeS002G033082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F02AtanDown ^ 2) 2 3 q11EdgeS002G033082F02AtanH3 q11EdgeS002G033082F02AtanH2 q11EdgeS002G033082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_85a4bc5f0bd481b5 : q11EdgeS002G033082F02AtanH1 = N3.frac (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanH1_exact : hsum (-q11EdgeS002G033082F02AtanDown ^ 2) 1 5 = q11EdgeS002G033082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge8 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (-31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F02AtanH1 = N3.frac (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_85a4bc5f0bd481b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F02AtanH2 = N3.frac (4665322177948022595832142950998512495122886761834659882351664063388197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6a9a01e891f8ce31
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31115130185006125729 : Int) * (4665322177948022595832142950998512495122886761834659882351664063388197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-145162106921849037731998565690356736264304876334446768310569497952956300024177799916620613 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH2) = N3.frac (-145162106921849037731998565690356736264304876334446768310569497952956300024177799916620613) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-145162106921849037731998565690356736264304876334446768310569497952956300024177799916620613 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH2)) = N3.frac (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH2)) = q11EdgeS002G033082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F02AtanDown ^ 2) 1 4 q11EdgeS002G033082F02AtanH2 q11EdgeS002G033082F02AtanH1 q11EdgeS002G033082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_010a99347827b97e : q11EdgeS002G033082F02AtanH0 = N3.frac (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanH0_exact : hsum (-q11EdgeS002G033082F02AtanDown ^ 2) 0 6 = q11EdgeS002G033082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge8 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (-31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F02AtanH0 = N3.frac (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_010a99347827b97e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F02AtanH1 = N3.frac (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_85a4bc5f0bd481b5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31115130185006125729 : Int) * (146903372434723865314771424566361629264638569791425326324485819189816443776641690677697377467 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-4570917557922873374044240067489000055801772389889280970453973675350310240556639082629374219445983941873373548443 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH1) = N3.frac (-4570917557922873374044240067489000055801772389889280970453973675350310240556639082629374219445983941873373548443) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-4570917557922873374044240067489000055801772389889280970453973675350310240556639082629374219445983941873373548443 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH1)) = N3.frac (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F02AtanDown ^ 2)) * q11EdgeS002G033082F02AtanH1)) = q11EdgeS002G033082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F02AtanDown ^ 2) 0 5 q11EdgeS002G033082F02AtanH1 q11EdgeS002G033082F02AtanH0 q11EdgeS002G033082F02AtanH1_exact hBridge33
theorem q11EdgeS002G033082F02AtanP0_exact : (q11EdgeS002G033082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_26af768bc6ed2679 : q11EdgeS002G033082F02AtanP1 = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanP1_exact : (q11EdgeS002G033082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G033082F02AtanP1 = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_26af768bc6ed2679
  have hBridge2 : q11EdgeS002G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge10 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (31115130185006125729 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02AtanP0 * (q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31115130185006125729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (31115130185006125729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F02AtanP0 * (q11EdgeS002G033082F02AtanDown ^ 2)) = q11EdgeS002G033082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02AtanDown ^ 2) 0 q11EdgeS002G033082F02AtanP0 q11EdgeS002G033082F02AtanP1 q11EdgeS002G033082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7cf88f8f70c673b : q11EdgeS002G033082F02AtanP2 = N3.frac (968151326429879339935626097254555781441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanP2_exact : (q11EdgeS002G033082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G033082F02AtanP2 = N3.frac (968151326429879339935626097254555781441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7cf88f8f70c673b
  have hBridge2 : q11EdgeS002G033082F02AtanP1 = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_26af768bc6ed2679
  have hBridge3 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge10 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31115130185006125729 : Int) * (31115130185006125729 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (968151326429879339935626097254555781441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02AtanP1 * (q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (968151326429879339935626097254555781441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (968151326429879339935626097254555781441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (968151326429879339935626097254555781441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F02AtanP1 * (q11EdgeS002G033082F02AtanDown ^ 2)) = q11EdgeS002G033082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02AtanDown ^ 2) 1 q11EdgeS002G033082F02AtanP1 q11EdgeS002G033082F02AtanP2 q11EdgeS002G033082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4b045f954599493 : q11EdgeS002G033082F02AtanP3 = N3.frac (30124154560652057568595575513898118746798230949317490795489) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanP3_exact : (q11EdgeS002G033082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G033082F02AtanP3 = N3.frac (30124154560652057568595575513898118746798230949317490795489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a4b045f954599493
  have hBridge2 : q11EdgeS002G033082F02AtanP2 = N3.frac (968151326429879339935626097254555781441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7cf88f8f70c673b
  have hBridge3 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge10 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (968151326429879339935626097254555781441 : Int) * (31115130185006125729 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (30124154560652057568595575513898118746798230949317490795489 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02AtanP2 * (q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (30124154560652057568595575513898118746798230949317490795489) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30124154560652057568595575513898118746798230949317490795489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (30124154560652057568595575513898118746798230949317490795489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F02AtanP2 * (q11EdgeS002G033082F02AtanDown ^ 2)) = q11EdgeS002G033082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02AtanDown ^ 2) 2 q11EdgeS002G033082F02AtanP2 q11EdgeS002G033082F02AtanP3 q11EdgeS002G033082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bbadf114b44e589f : q11EdgeS002G033082F02AtanP4 = N3.frac (937316990867934782142158568297895857039413183524762568579654377419038160036481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanP4_exact : (q11EdgeS002G033082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G033082F02AtanP4 = N3.frac (937316990867934782142158568297895857039413183524762568579654377419038160036481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bbadf114b44e589f
  have hBridge2 : q11EdgeS002G033082F02AtanP3 = N3.frac (30124154560652057568595575513898118746798230949317490795489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a4b045f954599493
  have hBridge3 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge10 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30124154560652057568595575513898118746798230949317490795489 : Int) * (31115130185006125729 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (937316990867934782142158568297895857039413183524762568579654377419038160036481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02AtanP3 * (q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (937316990867934782142158568297895857039413183524762568579654377419038160036481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (937316990867934782142158568297895857039413183524762568579654377419038160036481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (937316990867934782142158568297895857039413183524762568579654377419038160036481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F02AtanP3 * (q11EdgeS002G033082F02AtanDown ^ 2)) = q11EdgeS002G033082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02AtanDown ^ 2) 3 q11EdgeS002G033082F02AtanP3 q11EdgeS002G033082F02AtanP4 q11EdgeS002G033082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b609a9fb0c29971 : q11EdgeS002G033082F02AtanP5 = N3.frac (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanP5_exact : (q11EdgeS002G033082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G033082F02AtanP5 = N3.frac (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1b609a9fb0c29971
  have hBridge2 : q11EdgeS002G033082F02AtanP4 = N3.frac (937316990867934782142158568297895857039413183524762568579654377419038160036481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bbadf114b44e589f
  have hBridge3 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge10 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (937316990867934782142158568297895857039413183524762568579654377419038160036481 : Int) * (31115130185006125729 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02AtanP4 * (q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F02AtanP4 * (q11EdgeS002G033082F02AtanDown ^ 2)) = q11EdgeS002G033082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02AtanDown ^ 2) 4 q11EdgeS002G033082F02AtanP4 q11EdgeS002G033082F02AtanP5 q11EdgeS002G033082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a517399945d46358 : q11EdgeS002G033082F02AtanP6 = N3.frac (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanP6_exact : (q11EdgeS002G033082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G033082F02AtanP6 = N3.frac (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a517399945d46358
  have hBridge2 : q11EdgeS002G033082F02AtanP5 = N3.frac (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1b609a9fb0c29971
  have hBridge3 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5578093777 : Int) * (5578093777 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31115130185006125729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F02AtanDown ^ 2) = (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanDown) := pow_two q11EdgeS002G033082F02AtanDown
  have hBridge10 : (q11EdgeS002G033082F02AtanDown ^ 2) = N3.frac (31115130185006125729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29164740195473988638316029472767320356217910782668730680052236455982959524647703411488027112719649 : Int) * (31115130185006125729 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F02AtanP5 * (q11EdgeS002G033082F02AtanDown ^ 2)) = N3.frac (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F02AtanP5 * (q11EdgeS002G033082F02AtanDown ^ 2)) = q11EdgeS002G033082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F02AtanDown ^ 2) 5 q11EdgeS002G033082F02AtanP5 q11EdgeS002G033082F02AtanP6 q11EdgeS002G033082F02AtanP5_exact hBridge19
def q11EdgeS002G033082F02AtanSeries : QI := ⟨((11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Rat) / (45045 * 2 ^ 481)), ((11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G033082F02AtanShifted : QI := ⟨((11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Rat) / (45045 * 2 ^ 481)), ((11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G033082F02AtanPositive : QI := ⟨((8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G033082F02AtanValue : QI := ⟨((1682508554053 : Rat) / 1099511627776), ((1682508554055 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_53468787c26e5db5 : q11EdgeS002G033082F02AtanSeries.lo = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_825a2c4b226fed05 : q11EdgeS002G033082F02AtanSeries.hi = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanSeries_exact : atser q11EdgeS002G033082F02AtanRatio = q11EdgeS002G033082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082F02AtanRatio q11EdgeS002G033082F02AtanDown q11EdgeS002G033082F02AtanUp q11EdgeS002G033082F02AtanH0 q11EdgeS002G033082F02AtanP6 q11EdgeS002G033082F02AtanSeries
    q11EdgeS002G033082F02AtanDown_exact q11EdgeS002G033082F02AtanUp_exact q11EdgeS002G033082F02AtanH0_exact q11EdgeS002G033082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F02AtanDown = N3.frac (5578093777) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G033082F02AtanUp = N3.frac (44624750217) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082F02AtanH0 = N3.frac (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_010a99347827b97e
  have hBridge7 : q11EdgeS002G033082F02AtanP6 = N3.frac (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a517399945d46358
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5578093777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5578093777 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5578093777 : Int) * (8328433932936881232494295234236565066997500020344654951478327559876372464310092455677528863889454937407917030895717 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (46456785493470852536764518434095740946074342938041893180053495912113988132502281325309472074399648602277026500571715733653109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanH0) = N3.frac (46456785493470852536764518434095740946074342938041893180053495912113988132502281325309472074399648602277026500571715733653109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5578093777 : Int) * (907464687994054159557207016898399488110227053716011171224929726469232793457372279948384548832652699183342238022749121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (5061923128946880120427021536461696025887643018390326639472261974480339627148894629552385733046372635716854319975949656282320017 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanP6) = N3.frac (5061923128946880120427021536461696025887643018390326639472261974480339627148894629552385733046372635716854319975949656282320017) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5061923128946880120427021536461696025887643018390326639472261974480339627148894629552385733046372635716854319975949656282320017 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (5061923128946880120427021536461696025887643018390326639472261974480339627148894629552385733046372635716854319975949656282320017 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanP6) / (13 : Rat)) = N3.frac (5061923128946880120427021536461696025887643018390326639472261974480339627148894629552385733046372635716854319975949656282320017) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((46456785493470852536764518434095740946074342938041893180053495912113988132502281325309472074399648602277026500571715733653109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (5061923128946880120427021536461696025887643018390326639472261974480339627148894629552385733046372635716854319975949656282320017 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanH0) - ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanP6) / (13 : Rat))) = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((46456785493470852536764518434095740946074342938041893180053495912113988132502281325309472074399648602277026500571715733653109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (5061923128946880120427021536461696025887643018390326639472261974480339627148894629552385733046372635716854319975949656282320017 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11408070269244038278146930243051529907622430385754222078282876097444757230200180289290767475666961083306177658522808288096964778623715951560307463833 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanH0) + ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanP6) / (13 : Rat))) = N3.frac (11408070269244038278146930243051529907622430385754222078282876097444757230200180289290767475666961083306177658522808288096964778623715951560307463833) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44624750217 : Int) * 137438953472 - (5578093777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G033082F02AtanUp - q11EdgeS002G033082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11408070269244038278146930243051529907622430385754222078282876097444757230200180289290767475666961083306177658522808288096964778623715951560307463833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanH0) + ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F02AtanUp - q11EdgeS002G033082F02AtanDown)) = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082F02AtanSeries.lo = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53468787c26e5db5
  have hBridge52 : q11EdgeS002G033082F02AtanSeries.hi = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_825a2c4b226fed05
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanH0) - ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanP6) / (13 : Rat))) = q11EdgeS002G033082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanH0) + ((q11EdgeS002G033082F02AtanDown * q11EdgeS002G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F02AtanUp - q11EdgeS002G033082F02AtanDown)) = q11EdgeS002G033082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ded37309bd746a85 : q11EdgeS002G033082F02AtanShifted.lo = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_005c7ccacca104b5 : q11EdgeS002G033082F02AtanShifted.hi = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanShifted_exact : atanS q11EdgeS002G033082F02AtanReduced = q11EdgeS002G033082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082F02AtanReduced q11EdgeS002G033082F02AtanRatio q11EdgeS002G033082F02AtanIndex q11EdgeS002G033082F02AtanSeries q11EdgeS002G033082F02AtanShifted
    q11EdgeS002G033082F02AtanIndex_exact q11EdgeS002G033082F02AtanRatio_exact q11EdgeS002G033082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F02AtanSeries.lo = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53468787c26e5db5
  have hBridge5 : q11EdgeS002G033082F02AtanSeries.hi = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_825a2c4b226fed05
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082F02AtanSeries.lo) = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082F02AtanSeries.hi) = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082F02AtanShifted.lo = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ded37309bd746a85
  have hBridge17 : q11EdgeS002G033082F02AtanShifted.hi = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_005c7ccacca104b5
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082F02AtanSeries.lo) = q11EdgeS002G033082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082F02AtanSeries.hi) = q11EdgeS002G033082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_724f609c6a870bc8 : q11EdgeS002G033082F02AtanPositive.lo = N3.frac (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a20ca0c13f8c641 : q11EdgeS002G033082F02AtanPositive.hi = N3.frac (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F02AtanPositive_exact : atanP q11EdgeS002G033082F02AtanMagnitude = q11EdgeS002G033082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082F02AtanMagnitude q11EdgeS002G033082F02AtanReduced q11EdgeS002G033082F02AtanShifted q11EdgeS002G033082F02AtanPositive
    q11EdgeS002G033082F02AtanReduced_exact q11EdgeS002G033082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F02AtanMagnitude = N3.frac (93923527433699401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (93923527433699401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90111549601668150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082F02AtanShifted.lo = N3.frac (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ded37309bd746a85
  have hBridge24 : q11EdgeS002G033082F02AtanShifted.hi = N3.frac (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_005c7ccacca104b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11408070269499823046396114714807735305484267606457032821190377988268036339747773232517861299543744488614001719543781317673169934756653968203752363673 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F02AtanShifted.hi) = N3.frac (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11408070269244038243067802959449650673063171138074668618881509979999793618657404806142013859525121300508144528511445922579164341190384833523829746023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F02AtanShifted.lo) = N3.frac (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082F02AtanPositive.lo = N3.frac (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_724f609c6a870bc8
  have hBridge46 : q11EdgeS002G033082F02AtanPositive.hi = N3.frac (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a20ca0c13f8c641
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F02AtanShifted.hi) = q11EdgeS002G033082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F02AtanShifted.lo) = q11EdgeS002G033082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082F02AtanValue_exact : atanI q11EdgeS002G033082F02AtanArgument = q11EdgeS002G033082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082F02AtanArgument q11EdgeS002G033082F02AtanMagnitude q11EdgeS002G033082F02AtanPositive q11EdgeS002G033082F02AtanValue
    q11EdgeS002G033082F02AtanMagnitude_exact q11EdgeS002G033082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F02AtanArgument = N3.frac (93923527433699401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (93923527433699401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93923527433699401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F02AtanPositive.lo = N3.frac (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_724f609c6a870bc8
  have hBridge10 : q11EdgeS002G033082F02AtanPositive.hi = N3.frac (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a20ca0c13f8c641
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682508554053 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1115795737135314590953121844243230480527973672498500532408461877834251401973903067564934157041123246101991135377661614376650527328719038457674297393967892858404864 rfl
  have hInt13 : (8208466731563001160771118887607621823606772248038946445562817184400522794216279580489053296768677057277102377209025177748919713334312268066766730063709823932544139 : Int) * 1099511627776 < ((1682508554053 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4248399645897822542171574781124246030185435878601033521029752433625284958771959601743506563040015206080565173840316341568381747469618547434882502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G033082F02AtanPositive.lo) = N3.frac (1682508554053) 1099511627776 := root129_rdn_cert (1682508554053 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682508554055 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1115796502287909988091946356336252957144523399723166284529835845030770237515721875365563063729111254561947762853861981323691415575110491286327003411404597911093247 rfl
  have hInt17 : (8208466731567879868747164560784347656222566180773296573063986847670169991481806841819449875362312360997367748057819835522947530768430667647973569783381748678413173 : Int) * 1099511627776 ≤ (1682508554055 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4248398880745227145032750269031223553568886151376367768908378466428766123230140793942877656352027197620608546364115974621340859223227094606229796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G033082F02AtanPositive.hi) = N3.frac (1682508554055) 1099511627776 := root129_rup_cert (1682508554055 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082F02AtanValue.lo = N3.frac (1682508554053) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082F02AtanValue.hi = N3.frac (1682508554055) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682508554053 : Int) * 1099511627776 = (1682508554053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082F02AtanPositive.lo) = q11EdgeS002G033082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682508554055 : Int) * 1099511627776 = (1682508554055 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082F02AtanPositive.hi) = q11EdgeS002G033082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082F02 : EV := ⟨⟨((3490142089605 : Rat) / 1099511627776), ((3490142089743 : Rat) / 1099511627776)⟩, ⟨((3490766324503 : Rat) / 2199023255552), ((3490766324559 : Rat) / 2199023255552)⟩, ⟨((1682508554053 : Rat) / 1099511627776), ((1682508554055 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082F02AtU_exact : edge q11EdgeS002G033082F02U q11EdgeS002G033082Y = q11EdgeS002G033082F02 := by
  refine q11Edge082_exact q11EdgeS002G033082F02U q11EdgeS002G033082Y q11EdgeS002G033082F02LogArgument q11EdgeS002G033082F02AtanArgument q11EdgeS002G033082F02LogValue q11EdgeS002G033082F02AtanValue q11EdgeS002G033082F02
    q11EdgeS002G033082F02LogArgument_exact q11EdgeS002G033082F02AtanArgument_exact q11EdgeS002G033082F02LogValue_exact q11EdgeS002G033082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F02U = N3.frac (93923527433699401) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (93923527433699401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93923527433699401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082F02LogValue.lo = N3.frac (3490766324503) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G033082F02LogValue.hi = N3.frac (3490766324559) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3490766324503 : Int) * (2199023255552 : Int) = (3490766324503 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.lo) = N3.frac (3490766324503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3490766324559 : Int) * (2199023255552 : Int) = (3490766324559 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.hi) = N3.frac (3490766324559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082F02AtanValue.lo = N3.frac (1682508554053) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082F02AtanValue.hi = N3.frac (1682508554055) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3490766324503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1291743068951 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.lo) - (1 : Rat)) = N3.frac (1291743068951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (93923527433699401 : Int) * (1291743068951 : Int) * (42262509577913541842698240000 : Int) = (121325065573910305426950398351 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.lo) - (1 : Rat))) = N3.frac (121325065573910305426950398351) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1682508554053 : Int) * (16905003831165416737079296 : Int) = (5130948248202390516328125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.lo) = N3.frac (5130948248202390516328125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((121325065573910305426950398351 : Int) * 16905003831165416737079296 + (5130948248202390516328125 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (134152436194416281717770710851 : Int) * 42262509577913541842698240000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.lo)) = N3.frac (134152436194416281717770710851) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3490766324559 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1291743069007 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.hi) - (1 : Rat)) = N3.frac (1291743069007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (93923527433699401 : Int) * (1291743069007 : Int) * (42262509577913541842698240000 : Int) = (121325065579170022963237564807 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.hi) - (1 : Rat))) = N3.frac (121325065579170022963237564807) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1682508554055 : Int) * (16905003831165416737079296 : Int) = (5130948248208489680859375 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.hi) = N3.frac (5130948248208489680859375) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((121325065579170022963237564807 : Int) * 16905003831165416737079296 + (5130948248208489680859375 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (134152436199691247165386002307 : Int) * 42262509577913541842698240000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.hi)) = N3.frac (134152436199691247165386002307) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3490142089605 : Int) * 42262509577913541842698240000 ≤ (134152436194416281717770710851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28129230762026148663840997376 rfl
  have hInt80 : (134152436194416281717770710851 : Int) * 1099511627776 < ((3490142089605 : Int)+1) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14133278815887393178857242623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.lo))) = N3.frac (3490142089605) 1099511627776 := root129_rdn_cert (3490142089605 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3490142089743 : Int)-1) * 42262509577913541842698240000 < (134152436199691247165386002307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38051264357516482429407199231 rfl
  have hInt84 : (134152436199691247165386002307 : Int) * 1099511627776 ≤ (3490142089743 : Int) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4211245220397059413291040768 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.hi))) = N3.frac (3490142089743) 1099511627776 := root129_rup_cert (3490142089743 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082F02.g.lo = N3.frac (3490142089605) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3490142089605 : Int) * 1099511627776 = (3490142089605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.lo))) = q11EdgeS002G033082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082F02.g.hi = N3.frac (3490142089743) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3490142089743 : Int) * 1099511627776 = (3490142089743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F02AtanValue.hi))) = q11EdgeS002G033082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082F02.l.lo = N3.frac (3490766324503) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3490766324503 : Int) * 2199023255552 = (3490766324503 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.lo) = q11EdgeS002G033082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082F02.l.hi = N3.frac (3490766324559) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3490766324559 : Int) * 2199023255552 = (3490766324559 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F02LogValue.hi) = q11EdgeS002G033082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082F02.a.lo = N3.frac (1682508554053) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682508554053 : Int) * 1099511627776 = (1682508554053 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082F02AtanValue.lo = q11EdgeS002G033082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082F02.a.hi = N3.frac (1682508554055) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682508554055 : Int) * 1099511627776 = (1682508554055 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082F02AtanValue.hi = q11EdgeS002G033082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082F02_exact : edge (q11EdgeS002G033082X + frequencyEdge 2) q11EdgeS002G033082Y = q11EdgeS002G033082F02 := by
  rw [q11EdgeS002G033082F02U_exact]
  exact q11EdgeS002G033082F02AtU_exact

end Li2Lean.P0.Q11Data
end
