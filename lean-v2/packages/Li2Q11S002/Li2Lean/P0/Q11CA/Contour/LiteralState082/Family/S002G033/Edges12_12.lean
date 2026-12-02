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
def q11EdgeS002G033082F03U : Rat := ((113142291706069401 : Rat) / 19218764272370000)
def q11EdgeS002G033082F03LogArgument : Rat := ((12815709347493198435647882005061301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082F03AtanArgument : Rat := ((37714097235356467 : Rat) / 1270659277343750)
theorem q11EdgeS002G033082F03U_exact : q11EdgeS002G033082X + frequencyEdge 3 = q11EdgeS002G033082F03U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 2 + (7 : Int) * 19218764272370000) * (19218764272370000 : Int) = (113142291706069401 : Int) * 19218764272370000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G033082X + frequencyEdge 3) = N3.frac (113142291706069401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082F03U = N3.frac (113142291706069401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (113142291706069401 : Int) * 19218764272370000 = (113142291706069401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X + frequencyEdge 3) = q11EdgeS002G033082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082F03LogArgument_exact : q11EdgeS002G033082F03U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082F03LogArgument := by
  have hBridge1 : q11EdgeS002G033082F03U = N3.frac (113142291706069401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113142291706069401 : Int) * (113142291706069401 : Int) * (369360900156925575545416900000000 : Int) = (12801178172501300766809381028498801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082F03U * q11EdgeS002G033082F03U) = N3.frac (12801178172501300766809381028498801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03U ^ 2) = (q11EdgeS002G033082F03U * q11EdgeS002G033082F03U) := pow_two q11EdgeS002G033082F03U
  have hBridge8 : (q11EdgeS002G033082F03U ^ 2) = N3.frac (12801178172501300766809381028498801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((12801178172501300766809381028498801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (12815709347493198435647882005061301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082F03U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (12815709347493198435647882005061301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082F03LogArgument = N3.frac (12815709347493198435647882005061301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12815709347493198435647882005061301 : Int) * 369360900156925575545416900000000 = (12815709347493198435647882005061301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082F03U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082F03AtanArgument_exact : q11EdgeS002G033082F03U / q11EdgeS002G033082Y = q11EdgeS002G033082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G033082F03U = N3.frac (113142291706069401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113142291706069401 : Int) * 15375011417896 * (1270659277343750 : Int) = (37714097235356467 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082F03U / q11EdgeS002G033082Y) = N3.frac (37714097235356467) (1270659277343750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082F03AtanArgument = N3.frac (37714097235356467) (1270659277343750) := rfl
  have hInt10 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37714097235356467 : Int) * 1270659277343750 = (37714097235356467 : Int) * 1270659277343750 := rfl
  have hBridge13 : (q11EdgeS002G033082F03U / q11EdgeS002G033082Y) = q11EdgeS002G033082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082F03LogK : Int := 5
def q11EdgeS002G033082F03LogDown : Rat := ((1192179302121 : Rat) / 1099511627776)
def q11EdgeS002G033082F03LogUp : Rat := ((596089651061 : Rat) / 549755813888)
def q11EdgeS002G033082F03LogY : Rat := ((92667674345 : Rat) / 2291690929897)
theorem q11EdgeS002G033082F03LogK_exact : logRed q11EdgeS002G033082F03LogArgument = q11EdgeS002G033082F03LogK := by
  have hBridge1 : q11EdgeS002G033082F03LogArgument = N3.frac (12815709347493198435647882005061301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (45565400301929567522408355628701 : Int) * 12815709347493198435647882005061301 + (-1580981978123866543364926066261931 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082F03LogArgument.num = (12815709347493198435647882005061301 : Int) ∧ q11EdgeS002G033082F03LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (45565400301929567522408355628701) (-1580981978123866543364926066261931) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 113 ≤ 12815709347493198435647882005061301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12815709347493198435647882005061301 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12815709347493198435647882005061301 = 113 := N3.log2 hInt5 hInt6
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
  have hInt21 : (12815709347493198435647882005061301 : Int) * 1 * (11819548805021618417453340800000000 : Int) = (12815709347493198435647882005061301 : Int) * 369360900156925575545416900000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082F03LogArgument / pow2z (5 : Int)) = N3.frac (12815709347493198435647882005061301) (11819548805021618417453340800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (11819548805021618417453340800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11819548805021618417453340799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12815709347493198435647882005061301 : Int) * 3 ≤ (4 : Int) * 11819548805021618417453340800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8831067177606878362869717184816097 rfl
  have hBridge42 : (q11EdgeS002G033082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (11819548805021618417453340800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11819548805021618417453340799999999 rfl
  have hInt45 : (2 : Int) * 11819548805021618417453340800000000 ≤ (12815709347493198435647882005061301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14808030432436358472036964415183903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (113 : Int) - 108 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G033082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12815709347493198435647882005061301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G033082F03LogDown_exact : rdn (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK) = q11EdgeS002G033082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogArgument = N3.frac (12815709347493198435647882005061301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11819548805021618417453340800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12815709347493198435647882005061301 : Int) * 1 * (11819548805021618417453340800000000 : Int) = (12815709347493198435647882005061301 : Int) * 369360900156925575545416900000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK) = N3.frac (12815709347493198435647882005061301) (11819548805021618417453340800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11819548805021618417453340800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192179302121 : Int) * 11819548805021618417453340800000000 ≤ (12815709347493198435647882005061301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10572891830295247527753896374296576 rfl
  have hInt18 : (12815709347493198435647882005061301 : Int) * 1099511627776 < ((1192179302121 : Int)+1) * 11819548805021618417453340800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246656974726370889699444425703423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK)) = N3.frac (1192179302121) 1099511627776 := root129_rdn_cert (1192179302121 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F03LogDown = N3.frac (1192179302121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192179302121 : Int) * 1099511627776 = (1192179302121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK)) = q11EdgeS002G033082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F03LogUp_exact : rup (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK) = q11EdgeS002G033082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogArgument = N3.frac (12815709347493198435647882005061301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11819548805021618417453340800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12815709347493198435647882005061301 : Int) * 1 * (11819548805021618417453340800000000 : Int) = (12815709347493198435647882005061301 : Int) * 369360900156925575545416900000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK) = N3.frac (12815709347493198435647882005061301) (11819548805021618417453340800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11819548805021618417453340800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192179302122 : Int)-1) * 11819548805021618417453340800000000 < (12815709347493198435647882005061301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10572891830295247527753896374296575 rfl
  have hInt18 : (12815709347493198435647882005061301 : Int) * 1099511627776 ≤ (1192179302122 : Int) * 11819548805021618417453340800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1246656974726370889699444425703424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK)) = N3.frac (1192179302122) 1099511627776 := root129_rup_cert (1192179302122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F03LogUp = N3.frac (596089651061) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192179302122 : Int) * 549755813888 = (596089651061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082F03LogArgument / pow2z q11EdgeS002G033082F03LogK)) = q11EdgeS002G033082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F03LogY_exact : logCoordinate q11EdgeS002G033082F03LogDown = q11EdgeS002G033082F03LogY := by
  have hBridge1 : q11EdgeS002G033082F03LogDown = N3.frac (1192179302121) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192179302121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92667674345 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082F03LogDown - (1 : Rat)) = N3.frac (92667674345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192179302121 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291690929897 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082F03LogDown + (1 : Rat)) = N3.frac (2291690929897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92667674345 : Int) * 1099511627776 * (2291690929897 : Int) = (92667674345 : Int) * 1099511627776 * (2291690929897 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082F03LogDown - (1 : Rat)) / (q11EdgeS002G033082F03LogDown + (1 : Rat))) = N3.frac (92667674345) (2291690929897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082F03LogDown = ((q11EdgeS002G033082F03LogDown - (1 : Rat)) / (q11EdgeS002G033082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082F03LogDown = N3.frac (92667674345) (2291690929897) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt23 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92667674345 : Int) * 2291690929897 = (92667674345 : Int) * 2291690929897 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082F03LogDown = q11EdgeS002G033082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082F03LogH0 : Rat := ((2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732 : Rat) / 2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957)
def q11EdgeS002G033082F03LogH1 : Rat := ((175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151 : Rat) / 527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573)
def q11EdgeS002G033082F03LogH2 : Rat := ((100502550739937576107403110166629425144580487904657142408274556101581992069472 : Rat) / 501925793554892114028456261809180336352549519796734254822962547721645725372985)
def q11EdgeS002G033082F03LogH3 : Rat := ((2734085407462614582984131470166793852496657775635919 : Rat) / 19114256875600852273053289787325295879321596940840533)
def q11EdgeS002G033082F03LogH4 : Rat := ((57847606180710540993347924 : Rat) / 519932884499045480274630291)
def q11EdgeS002G033082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F03LogP1 : Rat := ((8587297868510971179025 : Rat) / 5251847318172176568430609)
def q11EdgeS002G033082F03LogP2 : Rat := ((73741684682533068856762749183194198599950625 : Rat) / 27581900253392283222299119462229864183725248110881)
def q11EdgeS002G033082F03LogP3 : Rat := ((633241811694724354598699658459953853862161682341924275163035640625 : Rat) / 144855928875870739979352456510585955657301448714786220728127719400186356529)
def q11EdgeS002G033082F03LogP4 : Rat := ((5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625 : Rat) / 760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161)
def q11EdgeS002G033082F03LogP5 : Rat := ((46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625 : Rat) / 3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049)
def q11EdgeS002G033082F03LogP6 : Rat := ((400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625 : Rat) / 20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841)
theorem q11EdgeS002G033082F03LogH6_exact : hsum (q11EdgeS002G033082F03LogY ^ 2) 6 0 = q11EdgeS002G033082F03LogH6 := by
  have hBridge1 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt2 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge6 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge8 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082F03LogH5_exact : hsum (q11EdgeS002G033082F03LogY ^ 2) 5 1 = q11EdgeS002G033082F03LogH5 := by
  have hBridge1 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt2 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge6 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge8 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8587297868510971179025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5251847318172176568430609 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH6)) = q11EdgeS002G033082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 5 0 q11EdgeS002G033082F03LogH6 q11EdgeS002G033082F03LogH5 q11EdgeS002G033082F03LogH6_exact hBridge32
theorem q11EdgeS002G033082F03LogH4_exact : hsum (q11EdgeS002G033082F03LogY ^ 2) 4 2 = q11EdgeS002G033082F03LogH4 := by
  have hBridge1 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt2 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge6 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge8 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogH4 = N3.frac (57847606180710540993347924) (519932884499045480274630291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57770320499893942252736699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8587297868510971179025 : Int) * (1 : Int) * (57770320499893942252736699 : Int) = (8587297868510971179025 : Int) * 5251847318172176568430609 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH5) = N3.frac (8587297868510971179025) (57770320499893942252736699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57770320499893942252736699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519932884499045480274630291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57770320499893942252736699 + (8587297868510971179025 : Int) * 9) * (519932884499045480274630291 : Int) = (57847606180710540993347924 : Int) * 9 * 57770320499893942252736699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH5)) = N3.frac (57847606180710540993347924) (519932884499045480274630291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519932884499045480274630291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519932884499045480274630291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57847606180710540993347924 : Int) * 519932884499045480274630291 = (57847606180710540993347924 : Int) * 519932884499045480274630291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH5)) = q11EdgeS002G033082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 4 1 q11EdgeS002G033082F03LogH5 q11EdgeS002G033082F03LogH4 q11EdgeS002G033082F03LogH5_exact hBridge32
theorem q11EdgeS002G033082F03LogH3_exact : hsum (q11EdgeS002G033082F03LogY ^ 2) 3 3 = q11EdgeS002G033082F03LogH3 := by
  have hBridge1 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt2 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge6 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge8 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogH3 = N3.frac (2734085407462614582984131470166793852496657775635919) (19114256875600852273053289787325295879321596940840533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F03LogH4 = N3.frac (57847606180710540993347924) (519932884499045480274630291) := rfl
  have hInt19 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519932884499045480274630291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2730608125085836039007612826760756554188799562977219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8587297868510971179025 : Int) * (57847606180710540993347924 : Int) * (2730608125085836039007612826760756554188799562977219 : Int) = (496754625254077710931234772291042615408316094100 : Int) * 5251847318172176568430609 * 519932884499045480274630291 := rfl
  have hBridge23 : ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH4) = N3.frac (496754625254077710931234772291042615408316094100) (2730608125085836039007612826760756554188799562977219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2730608125085836039007612826760756554188799562977219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19114256875600852273053289787325295879321596940840533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2730608125085836039007612826760756554188799562977219 + (496754625254077710931234772291042615408316094100 : Int) * 7) * (19114256875600852273053289787325295879321596940840533 : Int) = (2734085407462614582984131470166793852496657775635919 : Int) * 7 * 2730608125085836039007612826760756554188799562977219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH4)) = N3.frac (2734085407462614582984131470166793852496657775635919) (19114256875600852273053289787325295879321596940840533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19114256875600852273053289787325295879321596940840533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19114256875600852273053289787325295879321596940840533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2734085407462614582984131470166793852496657775635919 : Int) * 19114256875600852273053289787325295879321596940840533 = (2734085407462614582984131470166793852496657775635919 : Int) * 19114256875600852273053289787325295879321596940840533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH4)) = q11EdgeS002G033082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 3 2 q11EdgeS002G033082F03LogH4 q11EdgeS002G033082F03LogH3 q11EdgeS002G033082F03LogH4_exact hBridge32
theorem q11EdgeS002G033082F03LogH2_exact : hsum (q11EdgeS002G033082F03LogY ^ 2) 2 4 = q11EdgeS002G033082F03LogH2 := by
  have hBridge1 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt2 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge6 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge8 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogH2 = N3.frac (100502550739937576107403110166629425144580487904657142408274556101581992069472) (501925793554892114028456261809180336352549519796734254822962547721645725372985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F03LogH3 = N3.frac (2734085407462614582984131470166793852496657775635919) (19114256875600852273053289787325295879321596940840533) := rfl
  have hInt19 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19114256875600852273053289787325295879321596940840533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100385158710978422805691252361836067270509903959346850964592509544329145074597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8587297868510971179025 : Int) * (2734085407462614582984131470166793852496657775635919 : Int) * (100385158710978422805691252361836067270509903959346850964592509544329145074597 : Int) = (23478405791830660342371560958671574814116789062058288736409311450569398975 : Int) * 5251847318172176568430609 * 19114256875600852273053289787325295879321596940840533 := rfl
  have hBridge23 : ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH3) = N3.frac (23478405791830660342371560958671574814116789062058288736409311450569398975) (100385158710978422805691252361836067270509903959346850964592509544329145074597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100385158710978422805691252361836067270509903959346850964592509544329145074597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501925793554892114028456261809180336352549519796734254822962547721645725372985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100385158710978422805691252361836067270509903959346850964592509544329145074597 + (23478405791830660342371560958671574814116789062058288736409311450569398975 : Int) * 5) * (501925793554892114028456261809180336352549519796734254822962547721645725372985 : Int) = (100502550739937576107403110166629425144580487904657142408274556101581992069472 : Int) * 5 * 100385158710978422805691252361836067270509903959346850964592509544329145074597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH3)) = N3.frac (100502550739937576107403110166629425144580487904657142408274556101581992069472) (501925793554892114028456261809180336352549519796734254822962547721645725372985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501925793554892114028456261809180336352549519796734254822962547721645725372985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501925793554892114028456261809180336352549519796734254822962547721645725372985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100502550739937576107403110166629425144580487904657142408274556101581992069472 : Int) * 501925793554892114028456261809180336352549519796734254822962547721645725372985 = (100502550739937576107403110166629425144580487904657142408274556101581992069472 : Int) * 501925793554892114028456261809180336352549519796734254822962547721645725372985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH3)) = q11EdgeS002G033082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 2 3 q11EdgeS002G033082F03LogH3 q11EdgeS002G033082F03LogH2 q11EdgeS002G033082F03LogH3_exact hBridge32
theorem q11EdgeS002G033082F03LogH1_exact : hsum (q11EdgeS002G033082F03LogY ^ 2) 1 5 = q11EdgeS002G033082F03LogH1 := by
  have hBridge1 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt2 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge6 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge8 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogH1 = N3.frac (175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151) (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F03LogH2 = N3.frac (100502550739937576107403110166629425144580487904657142408274556101581992069472) (501925793554892114028456261809180336352549519796734254822962547721645725372985) := rfl
  have hInt19 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501925793554892114028456261809180336352549519796734254822962547721645725372985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8587297868510971179025 : Int) * (100502550739937576107403110166629425144580487904657142408274556101581992069472 : Int) * (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) = (172609067949796335321359251273793284904583243422889267853440178602900961954500734328228461509844960 : Int) * 5251847318172176568430609 * 501925793554892114028456261809180336352549519796734254822962547721645725372985 := rfl
  have hBridge23 : ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH2) = N3.frac (172609067949796335321359251273793284904583243422889267853440178602900961954500734328228461509844960) (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 + (172609067949796335321359251273793284904583243422889267853440178602900961954500734328228461509844960 : Int) * 3) * (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) = (175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151 : Int) * 3 * 527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH2)) = N3.frac (175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151) (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151 : Int) * 527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 = (175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151 : Int) * 527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH2)) = q11EdgeS002G033082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 1 4 q11EdgeS002G033082F03LogH2 q11EdgeS002G033082F03LogH1 q11EdgeS002G033082F03LogH2_exact hBridge32
theorem q11EdgeS002G033082F03LogH0_exact : hsum (q11EdgeS002G033082F03LogY ^ 2) 0 6 = q11EdgeS002G033082F03LogH0 := by
  have hBridge1 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt2 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge6 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge8 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F03LogH0 = N3.frac (2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732) (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F03LogH1 = N3.frac (175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151) (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573) := rfl
  have hInt19 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8587297868510971179025 : Int) * (175908451254796576040707346058167951223409167353711132679572718767934847171326906195840976553017558151 : Int) * (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) = (1510578268513380710946191221163297150537030298776272884969879251701399979519317786530097303853360107417351084177942968982775 : Int) * 5251847318172176568430609 * 527207526560540339116157960420682473815513752330864730235157835767995838628117216384538244274523139573 := rfl
  have hBridge23 : ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH1) = N3.frac (1510578268513380710946191221163297150537030298776272884969879251701399979519317786530097303853360107417351084177942968982775) (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 + (1510578268513380710946191221163297150537030298776272884969879251701399979519317786530097303853360107417351084177942968982775 : Int) * 1) * (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) = (2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732 : Int) * 1 * 2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH1)) = N3.frac (2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732) (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732 : Int) * 2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 = (2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732 : Int) * 2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F03LogY ^ 2) * q11EdgeS002G033082F03LogH1)) = q11EdgeS002G033082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 0 5 q11EdgeS002G033082F03LogH1 q11EdgeS002G033082F03LogH0 q11EdgeS002G033082F03LogH1_exact hBridge32
theorem q11EdgeS002G033082F03LogP0_exact : (q11EdgeS002G033082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F03LogP0 := by
  have hBridge1 : q11EdgeS002G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082F03LogP1_exact : (q11EdgeS002G033082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F03LogP1 := by
  have hBridge1 : q11EdgeS002G033082F03LogP1 = N3.frac (8587297868510971179025) (5251847318172176568430609) := rfl
  have hBridge2 : q11EdgeS002G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt4 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge8 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge10 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8587297868510971179025 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 1 * 5251847318172176568430609 := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogP0 * (q11EdgeS002G033082F03LogY ^ 2)) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8587297868510971179025 : Int) * 5251847318172176568430609 = (8587297868510971179025 : Int) * 5251847318172176568430609 := rfl
  have hBridge19 : (q11EdgeS002G033082F03LogP0 * (q11EdgeS002G033082F03LogY ^ 2)) = q11EdgeS002G033082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 0 q11EdgeS002G033082F03LogP0 q11EdgeS002G033082F03LogP1 q11EdgeS002G033082F03LogP0_exact hBridge19
theorem q11EdgeS002G033082F03LogP2_exact : (q11EdgeS002G033082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F03LogP2 := by
  have hBridge1 : q11EdgeS002G033082F03LogP2 = N3.frac (73741684682533068856762749183194198599950625) (27581900253392283222299119462229864183725248110881) := rfl
  have hBridge2 : q11EdgeS002G033082F03LogP1 = N3.frac (8587297868510971179025) (5251847318172176568430609) := rfl
  have hBridge3 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt4 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge8 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge10 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge9.trans hBridge8
  have hInt11 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27581900253392283222299119462229864183725248110881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8587297868510971179025 : Int) * (8587297868510971179025 : Int) * (27581900253392283222299119462229864183725248110881 : Int) = (73741684682533068856762749183194198599950625 : Int) * 5251847318172176568430609 * 5251847318172176568430609 := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogP1 * (q11EdgeS002G033082F03LogY ^ 2)) = N3.frac (73741684682533068856762749183194198599950625) (27581900253392283222299119462229864183725248110881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27581900253392283222299119462229864183725248110881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27581900253392283222299119462229864183725248110881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73741684682533068856762749183194198599950625 : Int) * 27581900253392283222299119462229864183725248110881 = (73741684682533068856762749183194198599950625 : Int) * 27581900253392283222299119462229864183725248110881 := rfl
  have hBridge19 : (q11EdgeS002G033082F03LogP1 * (q11EdgeS002G033082F03LogY ^ 2)) = q11EdgeS002G033082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 1 q11EdgeS002G033082F03LogP1 q11EdgeS002G033082F03LogP2 q11EdgeS002G033082F03LogP1_exact hBridge19
theorem q11EdgeS002G033082F03LogP3_exact : (q11EdgeS002G033082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F03LogP3 := by
  have hBridge1 : q11EdgeS002G033082F03LogP3 = N3.frac (633241811694724354598699658459953853862161682341924275163035640625) (144855928875870739979352456510585955657301448714786220728127719400186356529) := rfl
  have hBridge2 : q11EdgeS002G033082F03LogP2 = N3.frac (73741684682533068856762749183194198599950625) (27581900253392283222299119462229864183725248110881) := rfl
  have hBridge3 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt4 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge8 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge10 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge9.trans hBridge8
  have hInt11 : (27581900253392283222299119462229864183725248110881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144855928875870739979352456510585955657301448714786220728127719400186356529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73741684682533068856762749183194198599950625 : Int) * (8587297868510971179025 : Int) * (144855928875870739979352456510585955657301448714786220728127719400186356529 : Int) = (633241811694724354598699658459953853862161682341924275163035640625 : Int) * 27581900253392283222299119462229864183725248110881 * 5251847318172176568430609 := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogP2 * (q11EdgeS002G033082F03LogY ^ 2)) = N3.frac (633241811694724354598699658459953853862161682341924275163035640625) (144855928875870739979352456510585955657301448714786220728127719400186356529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144855928875870739979352456510585955657301448714786220728127719400186356529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144855928875870739979352456510585955657301448714786220728127719400186356529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (633241811694724354598699658459953853862161682341924275163035640625 : Int) * 144855928875870739979352456510585955657301448714786220728127719400186356529 = (633241811694724354598699658459953853862161682341924275163035640625 : Int) * 144855928875870739979352456510585955657301448714786220728127719400186356529 := rfl
  have hBridge19 : (q11EdgeS002G033082F03LogP2 * (q11EdgeS002G033082F03LogY ^ 2)) = q11EdgeS002G033082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 2 q11EdgeS002G033082F03LogP2 q11EdgeS002G033082F03LogP3 q11EdgeS002G033082F03LogP2_exact hBridge19
theorem q11EdgeS002G033082F03LogP4_exact : (q11EdgeS002G033082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F03LogP4 := by
  have hBridge1 : q11EdgeS002G033082F03LogP4 = N3.frac (5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625) (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161) := rfl
  have hBridge2 : q11EdgeS002G033082F03LogP3 = N3.frac (633241811694724354598699658459953853862161682341924275163035640625) (144855928875870739979352456510585955657301448714786220728127719400186356529) := rfl
  have hBridge3 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt4 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge8 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge10 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge9.trans hBridge8
  have hInt11 : (144855928875870739979352456510585955657301448714786220728127719400186356529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (633241811694724354598699658459953853862161682341924275163035640625 : Int) * (8587297868510971179025 : Int) * (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 : Int) = (5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625 : Int) * 144855928875870739979352456510585955657301448714786220728127719400186356529 * 5251847318172176568430609 := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogP3 * (q11EdgeS002G033082F03LogY ^ 2)) = N3.frac (5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625) (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625 : Int) * 760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 = (5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625 : Int) * 760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 := rfl
  have hBridge19 : (q11EdgeS002G033082F03LogP3 * (q11EdgeS002G033082F03LogY ^ 2)) = q11EdgeS002G033082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 3 q11EdgeS002G033082F03LogP3 q11EdgeS002G033082F03LogP4 q11EdgeS002G033082F03LogP3_exact hBridge19
theorem q11EdgeS002G033082F03LogP5_exact : (q11EdgeS002G033082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F03LogP5 := by
  have hBridge1 : q11EdgeS002G033082F03LogP5 = N3.frac (46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625) (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049) := rfl
  have hBridge2 : q11EdgeS002G033082F03LogP4 = N3.frac (5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625) (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161) := rfl
  have hBridge3 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt4 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge8 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge10 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge9.trans hBridge8
  have hInt11 : (760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5437836059818132232222669909507169637864072017101140879786411879214401532888252437890625 : Int) * (8587297868510971179025 : Int) * (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 : Int) = (46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625 : Int) * 760761221588081297425913362800407610123396468009905815635148392161610156750529893772782459270596161 * 5251847318172176568430609 := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogP4 * (q11EdgeS002G033082F03LogY ^ 2)) = N3.frac (46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625) (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625 : Int) * 3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 = (46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625 : Int) * 3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 := rfl
  have hBridge19 : (q11EdgeS002G033082F03LogP4 * (q11EdgeS002G033082F03LogY ^ 2)) = q11EdgeS002G033082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 4 q11EdgeS002G033082F03LogP4 q11EdgeS002G033082F03LogP5 q11EdgeS002G033082F03LogP4_exact hBridge19
theorem q11EdgeS002G033082F03LogP6_exact : (q11EdgeS002G033082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F03LogP6 := by
  have hBridge1 : q11EdgeS002G033082F03LogP6 = N3.frac (400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625) (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841) := rfl
  have hBridge2 : q11EdgeS002G033082F03LogP5 = N3.frac (46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625) (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049) := rfl
  have hBridge3 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hInt4 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge8 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge10 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge9.trans hBridge8
  have hInt11 : (3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46696318005788344888337745668950843501938746232801173778623178943764792466363670684163644141448303240244140625 : Int) * (8587297868510971179025 : Int) * (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 : Int) = (400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625 : Int) * 3995401781366753719180357374486284773008937568122745836228949552938542647989769769832979517397115867084361310319007590292049 * 5251847318172176568430609 := rfl
  have hBridge15 : (q11EdgeS002G033082F03LogP5 * (q11EdgeS002G033082F03LogY ^ 2)) = N3.frac (400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625) (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625 : Int) * 20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 = (400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625 : Int) * 20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 := rfl
  have hBridge19 : (q11EdgeS002G033082F03LogP5 * (q11EdgeS002G033082F03LogY ^ 2)) = q11EdgeS002G033082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03LogY ^ 2) 5 q11EdgeS002G033082F03LogP5 q11EdgeS002G033082F03LogP6 q11EdgeS002G033082F03LogP5_exact hBridge19
def q11EdgeS002G033082F03LogPositive : QI := ⟨((1949792982845 : Rat) / 549755813888), ((974896491423 : Rat) / 274877906944)⟩
theorem q11EdgeS002G033082F03LogPositive_exact : logPos q11EdgeS002G033082F03LogArgument q11EdgeS002G033082F03LogK = q11EdgeS002G033082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082F03LogArgument q11EdgeS002G033082F03LogK q11EdgeS002G033082F03LogDown q11EdgeS002G033082F03LogUp q11EdgeS002G033082F03LogY q11EdgeS002G033082F03LogH0 q11EdgeS002G033082F03LogP6 q11EdgeS002G033082F03LogPositive
    q11EdgeS002G033082F03LogDown_exact q11EdgeS002G033082F03LogUp_exact q11EdgeS002G033082F03LogY_exact q11EdgeS002G033082F03LogH0_exact q11EdgeS002G033082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F03LogDown = N3.frac (1192179302121) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082F03LogUp = N3.frac (596089651061) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082F03LogY = N3.frac (92667674345) (2291690929897) := rfl
  have hBridge7 : q11EdgeS002G033082F03LogH0 = N3.frac (2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732) (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957) := rfl
  have hBridge8 : q11EdgeS002G033082F03LogP6 = N3.frac (400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625) (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192179302121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192179302120 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291690929897 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291690929896 rfl
  have hInt15 : (0 : Int) * 2291690929897 ≤ (92667674345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92667674345 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G033082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92667674345 : Int) * (2770324012755673708102933851740158644845730765007839137391631919438111455036429768280784902860054655996879739135250203041372732 : Int) * (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 : Int) = (256719483444176397233561261912133532859200691295294158555953459438598187697129983878507585899228003970819853002313917725533056890738960540 : Int) * 2291690929897 * 2768813434487160327391987660518995347695193734709062864506662040186410055056910450494254805556201295889462388051072260072389957 := rfl
  have hBridge21 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0) = N3.frac (256719483444176397233561261912133532859200691295294158555953459438598187697129983878507585899228003970819853002313917725533056890738960540) (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (256719483444176397233561261912133532859200691295294158555953459438598187697129983878507585899228003970819853002313917725533056890738960540 : Int) * (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 : Int) = (513438966888352794467122523824267065718401382590588317111906918877196375394259967757015171798456007941639706004627835451066113781477921080 : Int) * 1 * 6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) = N3.frac (513438966888352794467122523824267065718401382590588317111906918877196375394259967757015171798456007941639706004627835451066113781477921080) (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48087101086897706397945226376506735399409376487414519367073799234018674327609023819595518506294690004823737542620854921488417038089717498668672786954346386562377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92667674345 : Int) * (400995192078416738386415428809105082077874649230480452292973021413240894325956261157594845162883630490162373966307963864004150390625 : Int) * (48087101086897706397945226376506735399409376487414519367073799234018674327609023819595518506294690004823737542620854921488417038089717498668672786954346386562377 : Int) = (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625 : Int) * 2291690929897 * 20983240130491322462661155005819582470926301341132387518420922121647542282736494783228634355579196424819988607441629900788979828912174653955900927841 := rfl
  have hBridge31 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) = N3.frac (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625) (48087101086897706397945226376506735399409376487414519367073799234018674327609023819595518506294690004823737542620854921488417038089717498668672786954346386562377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291690929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92667674345 : Int) * (92667674345 : Int) * (5251847318172176568430609 : Int) = (8587297868510971179025 : Int) * 2291690929897 * 2291690929897 := rfl
  have hBridge36 : (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) = N3.frac (8587297868510971179025) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G033082F03LogY ^ 2) = (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogY) := pow_two q11EdgeS002G033082F03LogY
  have hBridge38 : (q11EdgeS002G033082F03LogY ^ 2) = N3.frac (8587297868510971179025) (5251847318172176568430609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5251847318172176568430609 - (8587297868510971179025 : Int) * 1) * (5251847318172176568430609 : Int) = (5243260020303665597251584 : Int) * 1 * 5251847318172176568430609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2)) = N3.frac (5243260020303665597251584) (5251847318172176568430609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48087101086897706397945226376506735399409376487414519367073799234018674327609023819595518506294690004823737542620854921488417038089717498668672786954346386562377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5251847318172176568430609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48008473846681190546975892730573507034016862570226365613507550888890371058318289165097208190944127070520057763354241884363867734948820161701170904762305113751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5243260020303665597251584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625 : Int) * 5251847318172176568430609 * (48008473846681190546975892730573507034016862570226365613507550888890371058318289165097208190944127070520057763354241884363867734948820161701170904762305113751552 : Int) = (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625 : Int) * 48087101086897706397945226376506735399409376487414519367073799234018674327609023819595518506294690004823737542620854921488417038089717498668672786954346386562377 * (5243260020303665597251584 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))) = N3.frac (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625) (48008473846681190546975892730573507034016862570226365613507550888890371058318289165097208190944127070520057763354241884363867734948820161701170904762305113751552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48008473846681190546975892730573507034016862570226365613507550888890371058318289165097208190944127070520057763354241884363867734948820161701170904762305113751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625 : Int) * (24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 : Int) = (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625 : Int) * 1 * 48008473846681190546975892730573507034016862570226365613507550888890371058318289165097208190944127070520057763354241884363867734948820161701170904762305113751552 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2)))) = N3.frac (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625) (24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G033082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G033082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G033082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G033082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596089651061 : Int) * 1099511627776 - (1192179302121 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G033082F03LogUp - q11EdgeS002G033082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192179302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192179302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192179302121 : Int) = (1 : Int) * 1099511627776 * (1192179302121 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G033082F03LogUp - q11EdgeS002G033082F03LogDown) / q11EdgeS002G033082F03LogDown) = N3.frac (1) (1192179302121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((513438966888352794467122523824267065718401382590588317111906918877196375394259967757015171798456007941639706004627835451066113781477921080 : Int) * 24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 - (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625 : Int) * 6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429) * (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) = (448682334658619618319058351625772873472524923702223832632023065919965588090979234363099302055949607450476468788924252325477163283228323749124382550812226201555745 : Int) * 6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 * 24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) = N3.frac (448682334658619618319058351625772873472524923702223832632023065919965588090979234363099302055949607450476468788924252325477163283228323749124382550812226201555745) (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G033082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((448682334658619618319058351625772873472524923702223832632023065919965588090979234363099302055949607450476468788924252325477163283228323749124382550812226201555745 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256) * (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 : Int) = (1875506801321562965492795817232761608853566392305313734357419546041938527182923817086418935647646296839809132525931271236578657337337492218130039390622756544227546037874696830801 : Int) * 5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) + ((q11EdgeS002G033082F03LogK : Rat) * L2.lo)) = N3.frac (1875506801321562965492795817232761608853566392305313734357419546041938527182923817086418935647646296839809132525931271236578657337337492218130039390622756544227546037874696830801) (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((513438966888352794467122523824267065718401382590588317111906918877196375394259967757015171798456007941639706004627835451066113781477921080 : Int) * 24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 + (37159291873433446015989405728765680916876983924621267400973532480192918866434273089665771835004798751393679596881932397329564476126842041015625 : Int) * 6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429) * (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) = (448682334658619635486651197152024932859630370391968416229189639094991127340751240212227818348583774876063056561141275469357137042681091315383170521413249150774495 : Int) * 6345264634391186739987871162561926001991815365612980600714702847026305242295522077549035978601151870071838503796168049213236765092533844429 * 24004236923340595273487946365286753517008431285113182806753775444445185529159144582548604095472063535260028881677120942181933867474410080850585452381152556875776 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) = N3.frac (448682334658619635486651197152024932859630370391968416229189639094991127340751240212227818348583774876063056561141275469357137042681091315383170521413249150774495) (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192179302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((448682334658619635486651197152024932859630370391968416229189639094991127340751240212227818348583774876063056561141275469357137042681091315383170521413249150774495 : Int) * 1192179302121 + (1 : Int) * 5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256) * (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) = (448682334663270763651203823314179900254593992237869536716439223679209082831624596477592746056798232111590617625228791210267748434082216936524890803114916443614431 : Int) * 5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 * 1192179302121 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) + ((q11EdgeS002G033082F03LogUp - q11EdgeS002G033082F03LogDown) / q11EdgeS002G033082F03LogDown)) = N3.frac (448682334663270763651203823314179900254593992237869536716439223679209082831624596477592746056798232111590617625228791210267748434082216936524890803114916443614431) (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G033082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((448682334663270763651203823314179900254593992237869536716439223679209082831624596477592746056798232111590617625228791210267748434082216936524890803114916443614431 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256) * (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 : Int) = (1875506801322006533279953864463946130940944669758502812154027602672411589782339212131969056314820391674514274219673524756401342436862082507781971331582270579017691167793771004079 : Int) * 5544978729291677508175715610381240062428947626861145228360122127666837857235762398568727546054046676645066671667414937644026723386588728676485239500046240638304256 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) + ((q11EdgeS002G033082F03LogUp - q11EdgeS002G033082F03LogDown) / q11EdgeS002G033082F03LogDown)) + ((q11EdgeS002G033082F03LogK : Rat) * L2.hi)) = N3.frac (1875506801322006533279953864463946130940944669758502812154027602672411589782339212131969056314820391674514274219673524756401342436862082507781971331582270579017691167793771004079) (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899585965690 : Int) * 528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 ≤ (1875506801321562965492795817232761608853566392305313734357419546041938527182923817086418935647646296839809132525931271236578657337337492218130039390622756544227546037874696830801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468883625156842327372114024537267104914331346051867272695571236026275643295217844835938007132721213061794770623713119174579814855710314493087330474267051777587259956515963928576 rfl
  have hInt114 : (1875506801321562965492795817232761608853566392305313734357419546041938527182923817086418935647646296839809132525931271236578657337337492218130039390622756544227546037874696830801 : Int) * 1099511627776 < ((3899585965690 : Int)+1) * 528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59926754757601404715566373486456503334278924148971314908963116053767945079469578733619902456478489834806588902674566376493900677220892083878501234645439128012740043484036071423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) + ((q11EdgeS002G033082F03LogK : Rat) * L2.lo))) = N3.frac (3899585965690) 1099511627776 := root129_rdn_cert (3899585965690 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899585965692 : Int)-1) * 528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 < (1875506801322006533279953864463946130940944669758502812154027602672411589782339212131969056314820391674514274219673524756401342436862082507781971331582270579017691167793771004079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427781184929541415421617295423458643484603646303852482338463667549398887447429261424188239229565510848464251668031410292848932437458124783683902471384527232587503368291225698303 rfl
  have hInt118 : (1875506801322006533279953864463946130940944669758502812154027602672411589782339212131969056314820391674514274219673524756401342436862082507781971331582270579017691167793771004079 : Int) * 1099511627776 ≤ (3899585965692 : Int) * 528810379914443732087680398023723608248610270200838587604534352080043588374687423569557909589199702896601359526387685551073715532931206576965831708912490905600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101029194984902316666063102600264964764006623896986105266070684530644700927258162145369670359634192048137107858356275258224783095473081793281929237527963673012496631708774301696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) + ((q11EdgeS002G033082F03LogUp - q11EdgeS002G033082F03LogDown) / q11EdgeS002G033082F03LogDown)) + ((q11EdgeS002G033082F03LogK : Rat) * L2.hi))) = N3.frac (3899585965692) 1099511627776 := root129_rup_cert (3899585965692 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G033082F03LogPositive.lo = N3.frac (1949792982845) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G033082F03LogPositive.hi = N3.frac (974896491423) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899585965690 : Int) * 549755813888 = (1949792982845 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) + ((q11EdgeS002G033082F03LogK : Rat) * L2.lo))) = q11EdgeS002G033082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899585965692 : Int) * 274877906944 = (974896491423 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082F03LogY * q11EdgeS002G033082F03LogP6) / ((1 : Rat) - (q11EdgeS002G033082F03LogY ^ 2))))) + ((q11EdgeS002G033082F03LogUp - q11EdgeS002G033082F03LogDown) / q11EdgeS002G033082F03LogDown)) + ((q11EdgeS002G033082F03LogK : Rat) * L2.hi))) = q11EdgeS002G033082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G033082F03LogValue : QI := ⟨((1949792982845 : Rat) / 549755813888), ((974896491423 : Rat) / 274877906944)⟩
theorem q11EdgeS002G033082F03LogValue_exact : logI q11EdgeS002G033082F03LogArgument = q11EdgeS002G033082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082F03LogArgument q11EdgeS002G033082F03LogK q11EdgeS002G033082F03LogPositive q11EdgeS002G033082F03LogValue q11EdgeS002G033082F03LogK_exact q11EdgeS002G033082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F03LogArgument = N3.frac (12815709347493198435647882005061301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (12815709347493198435647882005061301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12815709347493198435647882005061300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F03LogPositive.lo = N3.frac (1949792982845) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G033082F03LogPositive.hi = N3.frac (974896491423) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G033082F03LogValue.lo = N3.frac (1949792982845) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G033082F03LogValue.hi = N3.frac (974896491423) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1949792982845 : Int) * 549755813888 = (1949792982845 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G033082F03LogPositive.lo = q11EdgeS002G033082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (974896491423 : Int) * 274877906944 = (974896491423 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G033082F03LogPositive.hi = q11EdgeS002G033082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082F03AtanMagnitude : Rat := ((37714097235356467 : Rat) / 1270659277343750)
def q11EdgeS002G033082F03AtanReduced : Rat := ((1270659277343750 : Rat) / 37714097235356467)
def q11EdgeS002G033082F03AtanRatio : Rat := ((1270659277343750 : Rat) / 37714097235356467)
def q11EdgeS002G033082F03AtanDown : Rat := ((37044626619 : Rat) / 1099511627776)
def q11EdgeS002G033082F03AtanUp : Rat := ((9261156655 : Rat) / 274877906944)
def q11EdgeS002G033082F03AtanIndex : Nat := 0
theorem q11EdgeS002G033082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082F03AtanArgument = q11EdgeS002G033082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082F03AtanArgument = N3.frac (37714097235356467) (1270659277343750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (0 : Int) * 1270659277343750 ≤ (37714097235356467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37714097235356467 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082F03AtanMagnitude = N3.frac (37714097235356467) (1270659277343750) := rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37714097235356467 : Int) * 1270659277343750 = (37714097235356467 : Int) * 1270659277343750 := rfl
  have hBridge11 : q11EdgeS002G033082F03AtanArgument = q11EdgeS002G033082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082F03AtanMagnitude = q11EdgeS002G033082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G033082F03AtanMagnitude = N3.frac (37714097235356467) (1270659277343750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (1 : Int) * 1270659277343750 < (37714097235356467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36443437958012716 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1270659277343750 * (37714097235356467 : Int) = (1270659277343750 : Int) * 1 * (37714097235356467 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082F03AtanMagnitude) = N3.frac (1270659277343750) (37714097235356467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082F03AtanReduced = N3.frac (1270659277343750) (37714097235356467) := rfl
  have hInt14 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1270659277343750 : Int) * 37714097235356467 = (1270659277343750 : Int) * 37714097235356467 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082F03AtanMagnitude) = q11EdgeS002G033082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082F03AtanIndex_exact : atIdx q11EdgeS002G033082F03AtanReduced = q11EdgeS002G033082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G033082F03AtanReduced = N3.frac (1270659277343750) (37714097235356467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37714097235356467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37714097235356466 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1270659277343750 : Int) * 8 < (1 : Int) * 37714097235356467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27548823016606466 rfl
  have hBridge13 : q11EdgeS002G033082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082F03AtanIndex]
theorem q11EdgeS002G033082F03AtanRatio_exact : (q11EdgeS002G033082F03AtanReduced - (q11EdgeS002G033082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082F03AtanReduced * ((q11EdgeS002G033082F03AtanIndex : Rat) / 4)) = q11EdgeS002G033082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G033082F03AtanReduced = N3.frac (1270659277343750) (37714097235356467) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1270659277343750 : Int) * 1 - (0 : Int) * 37714097235356467) * (37714097235356467 : Int) = (1270659277343750 : Int) * 37714097235356467 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082F03AtanReduced - ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1270659277343750) (37714097235356467) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1270659277343750 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37714097235356467 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082F03AtanReduced * ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082F03AtanReduced * ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1270659277343750 : Int) * 1 * (37714097235356467 : Int) = (1270659277343750 : Int) * 37714097235356467 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F03AtanReduced - ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F03AtanReduced * ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1270659277343750) (37714097235356467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082F03AtanRatio = N3.frac (1270659277343750) (37714097235356467) := rfl
  have hInt35 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37714097235356467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1270659277343750 : Int) * 37714097235356467 = (1270659277343750 : Int) * 37714097235356467 := rfl
  have hBridge38 : ((q11EdgeS002G033082F03AtanReduced - ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F03AtanReduced * ((q11EdgeS002G033082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082F03AtanDown_exact : rdn q11EdgeS002G033082F03AtanRatio = q11EdgeS002G033082F03AtanDown := by
  have hBridge1 : q11EdgeS002G033082F03AtanRatio = N3.frac (1270659277343750) (37714097235356467) := rfl
  have hInt2 : 0 < (37714097235356467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37044626619 : Int) * 37714097235356467 ≤ (1270659277343750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24461914618004927 rfl
  have hInt4 : (1270659277343750 : Int) * 1099511627776 < ((37044626619 : Int)+1) * 37714097235356467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13252182617351539 rfl
  have hBridge5 : (rdn q11EdgeS002G033082F03AtanRatio) = N3.frac (37044626619) 1099511627776 := root129_rdn_cert (37044626619 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37044626619 : Int) * 1099511627776 = (37044626619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082F03AtanRatio) = q11EdgeS002G033082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082F03AtanUp_exact : rup q11EdgeS002G033082F03AtanRatio = q11EdgeS002G033082F03AtanUp := by
  have hBridge1 : q11EdgeS002G033082F03AtanRatio = N3.frac (1270659277343750) (37714097235356467) := rfl
  have hInt2 : 0 < (37714097235356467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37044626620 : Int)-1) * 37714097235356467 < (1270659277343750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24461914618004926 rfl
  have hInt4 : (1270659277343750 : Int) * 1099511627776 ≤ (37044626620 : Int) * 37714097235356467 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13252182617351540 rfl
  have hBridge5 : (rup q11EdgeS002G033082F03AtanRatio) = N3.frac (37044626620) 1099511627776 := root129_rup_cert (37044626620 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F03AtanUp = N3.frac (9261156655) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37044626620 : Int) * 274877906944 = (9261156655 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082F03AtanRatio) = q11EdgeS002G033082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082F03AtanH0 : Rat := ((12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641 : Rat) / (5 * 2 ^ 400))
def q11EdgeS002G033082F03AtanH1 : Rat := ((10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197 : Rat) / (15 * 2 ^ 320))
def q11EdgeS002G033082F03AtanH2 : Rat := ((1765415739085232613099417662047184372746819850233911277070060255273501401 : Rat) / (5 * 2 ^ 240))
def q11EdgeS002G033082F03AtanH3 : Rat := ((1460212491384985454957047437185766527416771234725 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G033082F03AtanH4 : Rat := ((1207803025137168255584317 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G033082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F03AtanP1 : Rat := ((1372304361341123371161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082F03AtanP2 : Rat := ((1883219260155868500882889020594245366487921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082F03AtanP3 : Rat := ((2584350004073501986163815102579484135501559777056644546306246281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082F03AtanP4 : Rat := ((3546514781822016725804262205618718214064104059615630847646250382647203542686238902241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082F03AtanP5 : Rat := ((4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082F03AtanP6 : Rat := ((6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082F03AtanH6_exact : hsum (-q11EdgeS002G033082F03AtanDown ^ 2) 6 0 = q11EdgeS002G033082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge8 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (-1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082F03AtanH5_exact : hsum (-q11EdgeS002G033082F03AtanDown ^ 2) 5 1 = q11EdgeS002G033082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge8 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (-1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1372304361341123371161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH6)) = q11EdgeS002G033082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F03AtanDown ^ 2) 5 0 q11EdgeS002G033082F03AtanH6 q11EdgeS002G033082F03AtanH5 q11EdgeS002G033082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32d766dc17c578eb : q11EdgeS002G033082F03AtanH4 = N3.frac (1207803025137168255584317) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanH4_exact : hsum (-q11EdgeS002G033082F03AtanDown ^ 2) 4 2 = q11EdgeS002G033082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge8 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (-1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F03AtanH4 = N3.frac (1207803025137168255584317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32d766dc17c578eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1372304361341123371161 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-124754941940102124651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH5) = N3.frac (-124754941940102124651) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-124754941940102124651 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207803025137168255584317 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH5)) = N3.frac (1207803025137168255584317) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207803025137168255584317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207803025137168255584317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH5)) = q11EdgeS002G033082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F03AtanDown ^ 2) 4 1 q11EdgeS002G033082F03AtanH5 q11EdgeS002G033082F03AtanH4 q11EdgeS002G033082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a274ff5ba5f1d907 : q11EdgeS002G033082F03AtanH3 = N3.frac (1460212491384985454957047437185766527416771234725) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanH3_exact : hsum (-q11EdgeS002G033082F03AtanDown ^ 2) 3 3 = q11EdgeS002G033082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge8 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (-1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F03AtanH3 = N3.frac (1460212491384985454957047437185766527416771234725) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a274ff5ba5f1d907
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F03AtanH4 = N3.frac (1207803025137168255584317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_32d766dc17c578eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1372304361341123371161 : Int) * (1207803025137168255584317 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-184163706559637606662485075788070319880186893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH4) = N3.frac (-184163706559637606662485075788070319880186893) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-184163706559637606662485075788070319880186893 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460212491384985454957047437185766527416771234725 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH4)) = N3.frac (1460212491384985454957047437185766527416771234725) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460212491384985454957047437185766527416771234725 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460212491384985454957047437185766527416771234725 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH4)) = q11EdgeS002G033082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F03AtanDown ^ 2) 3 2 q11EdgeS002G033082F03AtanH4 q11EdgeS002G033082F03AtanH3 q11EdgeS002G033082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_287bf7602565a9da : q11EdgeS002G033082F03AtanH2 = N3.frac (1765415739085232613099417662047184372746819850233911277070060255273501401) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanH2_exact : hsum (-q11EdgeS002G033082F03AtanDown ^ 2) 2 4 = q11EdgeS002G033082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge8 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (-1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F03AtanH2 = N3.frac (1765415739085232613099417662047184372746819850233911277070060255273501401) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_287bf7602565a9da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F03AtanH3 = N3.frac (1460212491384985454957047437185766527416771234725) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a274ff5ba5f1d907
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1372304361341123371161 : Int) * (1460212491384985454957047437185766527416771234725 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-286265138630343296775967739146828616132809328341536210309189203823675 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH3) = N3.frac (-286265138630343296775967739146828616132809328341536210309189203823675) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-286265138630343296775967739146828616132809328341536210309189203823675 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1765415739085232613099417662047184372746819850233911277070060255273501401 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH3)) = N3.frac (1765415739085232613099417662047184372746819850233911277070060255273501401) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1765415739085232613099417662047184372746819850233911277070060255273501401 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1765415739085232613099417662047184372746819850233911277070060255273501401 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH3)) = q11EdgeS002G033082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F03AtanDown ^ 2) 2 3 q11EdgeS002G033082F03AtanH3 q11EdgeS002G033082F03AtanH2 q11EdgeS002G033082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_091dc9eb0dafad89 : q11EdgeS002G033082F03AtanH1 = N3.frac (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197) (((15 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanH1_exact : hsum (-q11EdgeS002G033082F03AtanDown ^ 2) 1 5 = q11EdgeS002G033082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge8 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (-1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F03AtanH1 = N3.frac (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_091dc9eb0dafad89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F03AtanH2 = N3.frac (1765415739085232613099417662047184372746819850233911277070060255273501401) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_287bf7602565a9da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-1372304361341123371161 : Int) * (1765415739085232613099417662047184372746819850233911277070060255273501401 : Int) * (((5 * 2 ^ 320 : Nat) : Int) : Int) = (-2422687718326927434073199523480109864214990967236875716464067940081312893392206786981376496561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH2) = N3.frac (-2422687718326927434073199523480109864214990967236875716464067940081312893392206786981376496561) (((5 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 320 : Nat) : Int) + (-2422687718326927434073199523480109864214990967236875716464067940081312893392206786981376496561 : Int) * 3) * (((15 * 2 ^ 320 : Nat) : Int) : Int) = (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197 : Int) * 3 * ((5 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH2)) = N3.frac (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197) (((15 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197 : Int) * ((15 * 2 ^ 320 : Nat) : Int) = (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197 : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH2)) = q11EdgeS002G033082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F03AtanDown ^ 2) 1 4 q11EdgeS002G033082F03AtanH2 q11EdgeS002G033082F03AtanH1 q11EdgeS002G033082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ebddda036d694b77 : q11EdgeS002G033082F03AtanH0 = N3.frac (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641) (((5 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanH0_exact : hsum (-q11EdgeS002G033082F03AtanDown ^ 2) 0 6 = q11EdgeS002G033082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge8 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (-1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F03AtanH0 = N3.frac (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebddda036d694b77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F03AtanH1 = N3.frac (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_091dc9eb0dafad89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-1372304361341123371161 : Int) * (10672667116449569629672888932277320243420877638881553222585815835290854690223026129753866305193197 : Int) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (-4882049210348578475138562211518139480568139082887819186984225390792271499388758762453349869185403557277769214014397239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH1) = N3.frac (-4882049210348578475138562211518139480568139082887819186984225390792271499388758762453349869185403557277769214014397239) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 400 : Nat) : Int) + (-4882049210348578475138562211518139480568139082887819186984225390792271499388758762453349869185403557277769214014397239 : Int) * 1) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641 : Int) * 1 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH1)) = N3.frac (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641 : Int) * ((5 * 2 ^ 400 : Nat) : Int) = (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641 : Int) * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F03AtanDown ^ 2)) * q11EdgeS002G033082F03AtanH1)) = q11EdgeS002G033082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F03AtanDown ^ 2) 0 5 q11EdgeS002G033082F03AtanH1 q11EdgeS002G033082F03AtanH0 q11EdgeS002G033082F03AtanH1_exact hBridge33
theorem q11EdgeS002G033082F03AtanP0_exact : (q11EdgeS002G033082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa831c01bb931063 : q11EdgeS002G033082F03AtanP1 = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanP1_exact : (q11EdgeS002G033082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G033082F03AtanP1 = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa831c01bb931063
  have hBridge2 : q11EdgeS002G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge10 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1372304361341123371161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03AtanP0 * (q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1372304361341123371161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1372304361341123371161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F03AtanP0 * (q11EdgeS002G033082F03AtanDown ^ 2)) = q11EdgeS002G033082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03AtanDown ^ 2) 0 q11EdgeS002G033082F03AtanP0 q11EdgeS002G033082F03AtanP1 q11EdgeS002G033082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3dd442b9168bacb0 : q11EdgeS002G033082F03AtanP2 = N3.frac (1883219260155868500882889020594245366487921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanP2_exact : (q11EdgeS002G033082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G033082F03AtanP2 = N3.frac (1883219260155868500882889020594245366487921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3dd442b9168bacb0
  have hBridge2 : q11EdgeS002G033082F03AtanP1 = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa831c01bb931063
  have hBridge3 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge10 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1372304361341123371161 : Int) * (1372304361341123371161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1883219260155868500882889020594245366487921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03AtanP1 * (q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (1883219260155868500882889020594245366487921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1883219260155868500882889020594245366487921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1883219260155868500882889020594245366487921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F03AtanP1 * (q11EdgeS002G033082F03AtanDown ^ 2)) = q11EdgeS002G033082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03AtanDown ^ 2) 1 q11EdgeS002G033082F03AtanP1 q11EdgeS002G033082F03AtanP2 q11EdgeS002G033082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33fed2c42809e798 : q11EdgeS002G033082F03AtanP3 = N3.frac (2584350004073501986163815102579484135501559777056644546306246281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanP3_exact : (q11EdgeS002G033082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G033082F03AtanP3 = N3.frac (2584350004073501986163815102579484135501559777056644546306246281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33fed2c42809e798
  have hBridge2 : q11EdgeS002G033082F03AtanP2 = N3.frac (1883219260155868500882889020594245366487921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3dd442b9168bacb0
  have hBridge3 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge10 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1883219260155868500882889020594245366487921 : Int) * (1372304361341123371161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2584350004073501986163815102579484135501559777056644546306246281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03AtanP2 * (q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (2584350004073501986163815102579484135501559777056644546306246281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2584350004073501986163815102579484135501559777056644546306246281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2584350004073501986163815102579484135501559777056644546306246281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F03AtanP2 * (q11EdgeS002G033082F03AtanDown ^ 2)) = q11EdgeS002G033082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03AtanDown ^ 2) 2 q11EdgeS002G033082F03AtanP2 q11EdgeS002G033082F03AtanP3 q11EdgeS002G033082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eb22090ba99eb8f9 : q11EdgeS002G033082F03AtanP4 = N3.frac (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanP4_exact : (q11EdgeS002G033082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G033082F03AtanP4 = N3.frac (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb22090ba99eb8f9
  have hBridge2 : q11EdgeS002G033082F03AtanP3 = N3.frac (2584350004073501986163815102579484135501559777056644546306246281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33fed2c42809e798
  have hBridge3 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge10 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2584350004073501986163815102579484135501559777056644546306246281 : Int) * (1372304361341123371161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03AtanP3 * (q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F03AtanP3 * (q11EdgeS002G033082F03AtanDown ^ 2)) = q11EdgeS002G033082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03AtanDown ^ 2) 3 q11EdgeS002G033082F03AtanP3 q11EdgeS002G033082F03AtanP4 q11EdgeS002G033082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29281511aad64a4a : q11EdgeS002G033082F03AtanP5 = N3.frac (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanP5_exact : (q11EdgeS002G033082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G033082F03AtanP5 = N3.frac (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29281511aad64a4a
  have hBridge2 : q11EdgeS002G033082F03AtanP4 = N3.frac (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb22090ba99eb8f9
  have hBridge3 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge10 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3546514781822016725804262205618718214064104059615630847646250382647203542686238902241 : Int) * (1372304361341123371161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03AtanP4 * (q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F03AtanP4 * (q11EdgeS002G033082F03AtanDown ^ 2)) = q11EdgeS002G033082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03AtanDown ^ 2) 4 q11EdgeS002G033082F03AtanP4 q11EdgeS002G033082F03AtanP5 q11EdgeS002G033082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62f5287b50651b2e : q11EdgeS002G033082F03AtanP6 = N3.frac (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanP6_exact : (q11EdgeS002G033082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G033082F03AtanP6 = N3.frac (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62f5287b50651b2e
  have hBridge2 : q11EdgeS002G033082F03AtanP5 = N3.frac (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29281511aad64a4a
  have hBridge3 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37044626619 : Int) * (37044626619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1372304361341123371161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F03AtanDown ^ 2) = (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanDown) := pow_two q11EdgeS002G033082F03AtanDown
  have hBridge10 : (q11EdgeS002G033082F03AtanDown ^ 2) = N3.frac (1372304361341123371161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4866897702655116156883575004556123010993340047553594615366265698043469058592675588043648953017273837671801 : Int) * (1372304361341123371161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F03AtanP5 * (q11EdgeS002G033082F03AtanDown ^ 2)) = N3.frac (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F03AtanP5 * (q11EdgeS002G033082F03AtanDown ^ 2)) = q11EdgeS002G033082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F03AtanDown ^ 2) 5 q11EdgeS002G033082F03AtanP5 q11EdgeS002G033082F03AtanP6 q11EdgeS002G033082F03AtanP5_exact hBridge19
def q11EdgeS002G033082F03AtanSeries : QI := ⟨((578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Rat) / (5 * 2 ^ 520)), ((578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Rat) / (5 * 2 ^ 520))⟩
def q11EdgeS002G033082F03AtanShifted : QI := ⟨((578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Rat) / (5 * 2 ^ 520)), ((578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Rat) / (5 * 2 ^ 520))⟩
def q11EdgeS002G033082F03AtanPositive : QI := ⟨((503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673 : Rat) / (95367431640625 * 2 ^ 520)), ((503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111 : Rat) / (95367431640625 * 2 ^ 520))⟩
def q11EdgeS002G033082F03AtanValue : QI := ⟨((1690078207009 : Rat) / 1099511627776), ((1690078207011 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fb54ea055ec45b6e : q11EdgeS002G033082F03AtanSeries.lo = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f18b5fb78ebfd3a0 : q11EdgeS002G033082F03AtanSeries.hi = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanSeries_exact : atser q11EdgeS002G033082F03AtanRatio = q11EdgeS002G033082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082F03AtanRatio q11EdgeS002G033082F03AtanDown q11EdgeS002G033082F03AtanUp q11EdgeS002G033082F03AtanH0 q11EdgeS002G033082F03AtanP6 q11EdgeS002G033082F03AtanSeries
    q11EdgeS002G033082F03AtanDown_exact q11EdgeS002G033082F03AtanUp_exact q11EdgeS002G033082F03AtanH0_exact q11EdgeS002G033082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F03AtanDown = N3.frac (37044626619) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082F03AtanUp = N3.frac (9261156655) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G033082F03AtanH0 = N3.frac (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebddda036d694b77
  have hBridge7 : q11EdgeS002G033082F03AtanP6 = N3.frac (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62f5287b50651b2e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (37044626619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37044626619 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (37044626619 : Int) * (12906367341224194369804457297803541232167960825063229744966312557312445838584817214385773416531503753622238090649723069641 : Int) * (((5 * 2 ^ 440 : Nat) : Int) : Int) = (478111559163306046798488128639061873761633300659086522968491643418890594212034897069284651640945518603532778843238466230601379373779 : Int) * 1099511627776 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanH0) = N3.frac (478111559163306046798488128639061873761633300659086522968491643418890594212034897069284651640945518603532778843238466230601379373779) (((5 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37044626619 : Int) * (6678864943554709732478329551983126138582392105147999292233954275727079444347518279316867447514966591437119153196653636626330961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (247416058072712732638585095762048458792163965503061021515683102538228232763203804736570704981907516794047201647183494249090933274164450859 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanP6) = N3.frac (247416058072712732638585095762048458792163965503061021515683102538228232763203804736570704981907516794047201647183494249090933274164450859) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (247416058072712732638585095762048458792163965503061021515683102538228232763203804736570704981907516794047201647183494249090933274164450859 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19032004467131748664506545827849881445551074269466232424283315579863710212554138825890054229377501291849784742091038019160841021089573143 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanP6) / (13 : Rat)) = N3.frac (19032004467131748664506545827849881445551074269466232424283315579863710212554138825890054229377501291849784742091038019160841021089573143) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : ((478111559163306046798488128639061873761633300659086522968491643418890594212034897069284651640945518603532778843238466230601379373779 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (19032004467131748664506545827849881445551074269466232424283315579863710212554138825890054229377501291849784742091038019160841021089573143 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((5 * 2 ^ 520 : Nat) : Int) : Int) = (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanH0) - ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanP6) / (13 : Rat))) = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt37 : ((478111559163306046798488128639061873761633300659086522968491643418890594212034897069284651640945518603532778843238466230601379373779 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (19032004467131748664506545827849881445551074269466232424283315579863710212554138825890054229377501291849784742091038019160841021089573143 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((5 * 2 ^ 520 : Nat) : Int) : Int) = (578001408528728030494700446269080888309691374251031928039784605495056565064850342195274872195077850823357118938782769747095236749174861252432788814651624819 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanH0) + ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanP6) / (13 : Rat))) = N3.frac (578001408528728030494700446269080888309691374251031928039784605495056565064850342195274872195077850823357118938782769747095236749174861252432788814651624819) (((5 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9261156655 : Int) * 1099511627776 - (37044626619 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G033082F03AtanUp - q11EdgeS002G033082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt47 : ((578001408528728030494700446269080888309691374251031928039784605495056565064850342195274872195077850823357118938782769747095236749174861252432788814651624819 : Int) * 1099511627776 + (1 : Int) * ((5 * 2 ^ 520 : Nat) : Int)) * (((5 * 2 ^ 520 : Nat) : Int) : Int) = (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * ((5 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanH0) + ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F03AtanUp - q11EdgeS002G033082F03AtanDown)) = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082F03AtanSeries.lo = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb54ea055ec45b6e
  have hBridge52 : q11EdgeS002G033082F03AtanSeries.hi = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18b5fb78ebfd3a0
  have hInt53 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt54 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt55 : (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * ((5 * 2 ^ 520 : Nat) : Int) = (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanH0) - ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanP6) / (13 : Rat))) = q11EdgeS002G033082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt58 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt59 : (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * ((5 * 2 ^ 520 : Nat) : Int) = (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanH0) + ((q11EdgeS002G033082F03AtanDown * q11EdgeS002G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F03AtanUp - q11EdgeS002G033082F03AtanDown)) = q11EdgeS002G033082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c06e85939c08ddb1 : q11EdgeS002G033082F03AtanShifted.lo = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37859e039b738c46 : q11EdgeS002G033082F03AtanShifted.hi = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanShifted_exact : atanS q11EdgeS002G033082F03AtanReduced = q11EdgeS002G033082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082F03AtanReduced q11EdgeS002G033082F03AtanRatio q11EdgeS002G033082F03AtanIndex q11EdgeS002G033082F03AtanSeries q11EdgeS002G033082F03AtanShifted
    q11EdgeS002G033082F03AtanIndex_exact q11EdgeS002G033082F03AtanRatio_exact q11EdgeS002G033082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F03AtanSeries.lo = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb54ea055ec45b6e
  have hBridge5 : q11EdgeS002G033082F03AtanSeries.hi = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18b5fb78ebfd3a0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt8 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt9 : ((0 : Int) * ((5 * 2 ^ 520 : Nat) : Int) + (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * 1) * (((5 * 2 ^ 520 : Nat) : Int) : Int) = (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * 1 * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082F03AtanSeries.lo) = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt13 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : ((0 : Int) * ((5 * 2 ^ 520 : Nat) : Int) + (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * 1) * (((5 * 2 ^ 520 : Nat) : Int) : Int) = (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * 1 * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082F03AtanSeries.hi) = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082F03AtanShifted.lo = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c06e85939c08ddb1
  have hBridge17 : q11EdgeS002G033082F03AtanShifted.hi = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37859e039b738c46
  have hInt18 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt19 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt20 : (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * ((5 * 2 ^ 520 : Nat) : Int) = (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082F03AtanSeries.lo) = q11EdgeS002G033082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt24 : (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * ((5 * 2 ^ 520 : Nat) : Int) = (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082F03AtanSeries.hi) = q11EdgeS002G033082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_65508eea57e936a8 : q11EdgeS002G033082F03AtanPositive.lo = N3.frac (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bd792e20a9a8ead : q11EdgeS002G033082F03AtanPositive.hi = N3.frac (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F03AtanPositive_exact : atanP q11EdgeS002G033082F03AtanMagnitude = q11EdgeS002G033082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082F03AtanMagnitude q11EdgeS002G033082F03AtanReduced q11EdgeS002G033082F03AtanShifted q11EdgeS002G033082F03AtanPositive
    q11EdgeS002G033082F03AtanReduced_exact q11EdgeS002G033082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F03AtanMagnitude = N3.frac (37714097235356467) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (1 : Int) * 1270659277343750 < (37714097235356467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36443437958012716 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082F03AtanShifted.lo = N3.frac (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c06e85939c08ddb1
  have hBridge24 : q11EdgeS002G033082F03AtanShifted.hi = N3.frac (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699) (((5 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37859e039b738c46
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt33 : ((157079632679489661923 : Int) * ((5 * 2 ^ 520 : Nat) : Int) - (578001408544336773246280407425988874458657205779774918753109461249352349862977200889373700295679381338674578794581904402702269863652101130829230241183075699 : Int) * 100000000000000000000) * (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) = (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673 : Int) * 100000000000000000000 * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F03AtanShifted.hi) = N3.frac (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt42 : (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt43 : ((314159265358979323847 : Int) * ((5 * 2 ^ 520 : Nat) : Int) - (578001408528728030304380401597763401664625915972533113584273862800394240822017186396637770069536462564456576645007756828597389328264481060824378603755893389 : Int) * 200000000000000000000) * (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) = (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111 : Int) * 200000000000000000000 * ((5 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F03AtanShifted.lo) = N3.frac (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082F03AtanPositive.lo = N3.frac (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65508eea57e936a8
  have hBridge46 : q11EdgeS002G033082F03AtanPositive.hi = N3.frac (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bd792e20a9a8ead
  have hInt47 : (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt48 : (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt49 : (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673 : Int) * ((95367431640625 * 2 ^ 520 : Nat) : Int) = (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673 : Int) * ((95367431640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F03AtanShifted.hi) = q11EdgeS002G033082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt52 : (((95367431640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt53 : (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111 : Int) * ((95367431640625 * 2 ^ 520 : Nat) : Int) = (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111 : Int) * ((95367431640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F03AtanShifted.lo) = q11EdgeS002G033082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082F03AtanValue_exact : atanI q11EdgeS002G033082F03AtanArgument = q11EdgeS002G033082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082F03AtanArgument q11EdgeS002G033082F03AtanMagnitude q11EdgeS002G033082F03AtanPositive q11EdgeS002G033082F03AtanValue
    q11EdgeS002G033082F03AtanMagnitude_exact q11EdgeS002G033082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F03AtanArgument = N3.frac (37714097235356467) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (0 : Int) * 1270659277343750 ≤ (37714097235356467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37714097235356467 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F03AtanPositive.lo = N3.frac (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65508eea57e936a8
  have hBridge10 : q11EdgeS002G033082F03AtanPositive.hi = N3.frac (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111) (((95367431640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bd792e20a9a8ead
  have hInt11 : 0 < ((95367431640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt12 : (1690078207009 : Int) * ((95367431640625 * 2 ^ 520 : Nat) : Int) ≤ (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 190516889462252418417619622304663224328617192174576884739587946962252830023586079656884348184492439720880045119625383772035570426746368095969116042106331677224192335413248 rfl
  have hInt13 : (503158492341309936660327958650628467402158775198632641561824755972632948400332966284942644390449170885785393455266681913089530634654903163413124776401879920518462978795673 : Int) * 1099511627776 < ((1690078207009 : Int)+1) * ((95367431640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136822171327361768583699347378096690893047012429729594208741189847360549616881375831442661048097975994208623293130623328886155227842171209363736716831268322775807664586751 rfl
  have hBridge14 : (rdn q11EdgeS002G033082F03AtanPositive.lo) = N3.frac (1690078207009) 1099511627776 := root129_rdn_cert (1690078207009 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95367431640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95367431640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt16 : ((1690078207011 : Int)-1) * ((95367431640625 * 2 ^ 520 : Nat) : Int) < (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 190516895253118559460326272955601786999713393052488382696319426307615442562555071893313231011406614887184946900129725170014384871949281424170885516583337749570257877467135 rfl
  have hInt17 : (503158492341607649807066201306952054709732189997288327375436807739996485743518215761042711910945799063919357949167788356710614550895235400570352797783708998385154098059111 : Int) * 1099511627776 ≤ (1690078207011 : Int) * ((95367431640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136822165536495627540992696727158128221950811551818096252009710501997937077912383595013778221183800827903721512626281930907340782639257881161967242354262250429742122532864 rfl
  have hBridge18 : (rup q11EdgeS002G033082F03AtanPositive.hi) = N3.frac (1690078207011) 1099511627776 := root129_rup_cert (1690078207011 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082F03AtanValue.lo = N3.frac (1690078207009) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082F03AtanValue.hi = N3.frac (1690078207011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690078207009 : Int) * 1099511627776 = (1690078207009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082F03AtanPositive.lo) = q11EdgeS002G033082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690078207011 : Int) * 1099511627776 = (1690078207011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082F03AtanPositive.hi) = q11EdgeS002G033082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082F03 : EV := ⟨⟨((2670445412417 : Rat) / 549755813888), ((2670445412421 : Rat) / 549755813888)⟩, ⟨((1949792982845 : Rat) / 1099511627776), ((974896491423 : Rat) / 549755813888)⟩, ⟨((1690078207009 : Rat) / 1099511627776), ((1690078207011 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082F03AtU_exact : edge q11EdgeS002G033082F03U q11EdgeS002G033082Y = q11EdgeS002G033082F03 := by
  refine q11Edge082_exact q11EdgeS002G033082F03U q11EdgeS002G033082Y q11EdgeS002G033082F03LogArgument q11EdgeS002G033082F03AtanArgument q11EdgeS002G033082F03LogValue q11EdgeS002G033082F03AtanValue q11EdgeS002G033082F03
    q11EdgeS002G033082F03LogArgument_exact q11EdgeS002G033082F03AtanArgument_exact q11EdgeS002G033082F03LogValue_exact q11EdgeS002G033082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F03U = N3.frac (113142291706069401) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (113142291706069401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113142291706069401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082F03LogValue.lo = N3.frac (1949792982845) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G033082F03LogValue.hi = N3.frac (974896491423) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1949792982845 : Int) * (1099511627776 : Int) = (1949792982845 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.lo) = N3.frac (1949792982845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (974896491423 : Int) * (549755813888 : Int) = (974896491423 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.hi) = N3.frac (974896491423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082F03AtanValue.lo = N3.frac (1690078207009) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082F03AtanValue.hi = N3.frac (1690078207011) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1949792982845 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850281355069 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.lo) - (1 : Rat)) = N3.frac (850281355069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (113142291706069401 : Int) * (850281355069 : Int) * (21131254788956770921349120000 : Int) = (96202781107448770134037143669 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.lo) - (1 : Rat))) = N3.frac (96202781107448770134037143669) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1690078207009 : Int) * (16905003831165416737079296 : Int) = (5154032527613943974765625 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.lo) = N3.frac (5154032527613943974765625) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((96202781107448770134037143669 : Int) * 16905003831165416737079296 + (5154032527613943974765625 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (102645321766966200102494174919 : Int) * 21131254788956770921349120000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.lo)) = N3.frac (102645321766966200102494174919) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((974896491423 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425140677535 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.hi) - (1 : Rat)) = N3.frac (425140677535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2113125478895677092134912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (113142291706069401 : Int) * (425140677535 : Int) * (2113125478895677092134912000 : Int) = (9620278110756191242574321307 : Int) * 19218764272370000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.hi) - (1 : Rat))) = N3.frac (9620278110756191242574321307) (2113125478895677092134912000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1690078207011 : Int) * (16905003831165416737079296 : Int) = (5154032527620043139296875 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.hi) = N3.frac (5154032527620043139296875) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2113125478895677092134912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1056562739447838546067456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((9620278110756191242574321307 : Int) * 16905003831165416737079296 + (5154032527620043139296875 : Int) * 2113125478895677092134912000) * (1056562739447838546067456000 : Int) = (5132266088354348317493215341 : Int) * 2113125478895677092134912000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.hi)) = N3.frac (5132266088354348317493215341) (1056562739447838546067456000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5340890824834 : Int) * 21131254788956770921349120000 ≤ (102645321766966200102494174919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19550379373220645867716870144 rfl
  have hInt80 : (102645321766966200102494174919 : Int) * 1099511627776 < ((5340890824834 : Int)+1) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580875415736125053632249855 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.lo))) = N3.frac (5340890824834) 1099511627776 := root129_rdn_cert (5340890824834 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1056562739447838546067456000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5340890824842 : Int)-1) * 1056562739447838546067456000 < (5132266088354348317493215341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220774453842802752530415615 rfl
  have hInt84 : (5132266088354348317493215341 : Int) * 1099511627776 ≤ (5340890824842 : Int) * 1056562739447838546067456000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 835788285605035793537040384 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.hi))) = N3.frac (5340890824842) 1099511627776 := root129_rup_cert (5340890824842 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082F03.g.lo = N3.frac (2670445412417) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5340890824834 : Int) * 549755813888 = (2670445412417 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.lo))) = q11EdgeS002G033082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082F03.g.hi = N3.frac (2670445412421) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5340890824842 : Int) * 549755813888 = (2670445412421 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F03AtanValue.hi))) = q11EdgeS002G033082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082F03.l.lo = N3.frac (1949792982845) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1949792982845 : Int) * 1099511627776 = (1949792982845 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.lo) = q11EdgeS002G033082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082F03.l.hi = N3.frac (974896491423) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (974896491423 : Int) * 549755813888 = (974896491423 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F03LogValue.hi) = q11EdgeS002G033082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082F03.a.lo = N3.frac (1690078207009) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690078207009 : Int) * 1099511627776 = (1690078207009 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082F03AtanValue.lo = q11EdgeS002G033082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082F03.a.hi = N3.frac (1690078207011) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690078207011 : Int) * 1099511627776 = (1690078207011 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082F03AtanValue.hi = q11EdgeS002G033082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082F03_exact : edge (q11EdgeS002G033082X + frequencyEdge 3) q11EdgeS002G033082Y = q11EdgeS002G033082F03 := by
  rw [q11EdgeS002G033082F03U_exact]
  exact q11EdgeS002G033082F03AtU_exact

end Li2Lean.P0.Q11Data
end
