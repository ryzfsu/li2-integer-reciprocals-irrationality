/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G032.Coordinates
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
def q11EdgeS000G032082F03U : Rat := ((28173839139776271 : Rat) / 4771335707551250)
def q11EdgeS000G032082F03LogArgument : Rat := ((793839332255532641958897840915441 : Rat) / 22765644434153587466271376562500)
def q11EdgeS000G032082F03AtanArgument : Rat := ((9391279713258757 : Rat) / 90750195312500)
theorem q11EdgeS000G032082F03U_exact : q11EdgeS000G032082X + frequencyEdge 3 = q11EdgeS000G032082F03U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 2 + (7 : Int) * 2385667853775625) * (4771335707551250 : Int) = (28173839139776271 : Int) * 2385667853775625 * 2 := rfl
  have hBridge7 : (q11EdgeS000G032082X + frequencyEdge 3) = N3.frac (28173839139776271) (4771335707551250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082F03U = N3.frac (28173839139776271) (4771335707551250) := rfl
  have hInt9 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28173839139776271 : Int) * 4771335707551250 = (28173839139776271 : Int) * 4771335707551250 := rfl
  have hBridge12 : (q11EdgeS000G032082X + frequencyEdge 3) = q11EdgeS000G032082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082F03LogArgument_exact : q11EdgeS000G032082F03U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082F03LogArgument := by
  have hBridge1 : q11EdgeS000G032082F03U = N3.frac (28173839139776271) (4771335707551250) := rfl
  have hInt2 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28173839139776271 : Int) * (28173839139776271 : Int) * (22765644434153587466271376562500 : Int) = (793765211873989329886143934665441 : Int) * 4771335707551250 * 4771335707551250 := rfl
  have hBridge6 : (q11EdgeS000G032082F03U * q11EdgeS000G032082F03U) = N3.frac (793765211873989329886143934665441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03U ^ 2) = (q11EdgeS000G032082F03U * q11EdgeS000G032082F03U) := pow_two q11EdgeS000G032082F03U
  have hBridge8 : (q11EdgeS000G032082F03U ^ 2) = N3.frac (793765211873989329886143934665441) (22765644434153587466271376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((793765211873989329886143934665441 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 22765644434153587466271376562500) * (22765644434153587466271376562500 : Int) = (793839332255532641958897840915441 : Int) * 22765644434153587466271376562500 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082F03U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (793839332255532641958897840915441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082F03LogArgument = N3.frac (793839332255532641958897840915441) (22765644434153587466271376562500) := rfl
  have hInt23 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (793839332255532641958897840915441 : Int) * 22765644434153587466271376562500 = (793839332255532641958897840915441 : Int) * 22765644434153587466271376562500 := rfl
  have hBridge26 : ((q11EdgeS000G032082F03U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082F03AtanArgument_exact : q11EdgeS000G032082F03U / q11EdgeS000G032082Y = q11EdgeS000G032082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G032082F03U = N3.frac (28173839139776271) (4771335707551250) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28173839139776271 : Int) * 3817068566041 * (90750195312500 : Int) = (9391279713258757 : Int) * 4771335707551250 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082F03U / q11EdgeS000G032082Y) = N3.frac (9391279713258757) (90750195312500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082F03AtanArgument = N3.frac (9391279713258757) (90750195312500) := rfl
  have hInt10 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9391279713258757 : Int) * 90750195312500 = (9391279713258757 : Int) * 90750195312500 := rfl
  have hBridge13 : (q11EdgeS000G032082F03U / q11EdgeS000G032082Y) = q11EdgeS000G032082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082F03LogK : Int := 5
def q11EdgeS000G032082F03LogDown : Rat := ((1198126055311 : Rat) / 1099511627776)
def q11EdgeS000G032082F03LogUp : Rat := ((74882878457 : Rat) / 68719476736)
def q11EdgeS000G032082F03LogY : Rat := ((98614427535 : Rat) / 2297637683087)
theorem q11EdgeS000G032082F03LogK_exact : logRed q11EdgeS000G032082F03LogArgument = q11EdgeS000G032082F03LogK := by
  have hBridge1 : q11EdgeS000G032082F03LogArgument = N3.frac (793839332255532641958897840915441) (22765644434153587466271376562500) := rfl
  have hInt2 : (22765644434153587466271376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7380487855499252599848770958339 : Int) * 793839332255532641958897840915441 + (257358036486764001361891661955685 : Int) * 22765644434153587466271376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082F03LogArgument.num = (793839332255532641958897840915441 : Int) ∧ q11EdgeS000G032082F03LogArgument.den = (22765644434153587466271376562500 : Nat) := N3.canonical hInt2 (-7380487855499252599848770958339) (257358036486764001361891661955685) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 793839332255532641958897840915441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (793839332255532641958897840915441 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 793839332255532641958897840915441 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 22765644434153587466271376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (22765644434153587466271376562500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 22765644434153587466271376562500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (793839332255532641958897840915441 : Int) * 1 * (728500621892914798920684050000000 : Int) = (793839332255532641958897840915441 : Int) * 22765644434153587466271376562500 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082F03LogArgument / pow2z (5 : Int)) = N3.frac (793839332255532641958897840915441) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (728500621892914798920684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728500621892914798920684049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (793839332255532641958897840915441 : Int) * 3 ≤ (4 : Int) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532484490805061269806042677253677 rfl
  have hBridge42 : (q11EdgeS000G032082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (728500621892914798920684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728500621892914798920684049999999 rfl
  have hInt45 : (2 : Int) * 728500621892914798920684050000000 ≤ (793839332255532641958897840915441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 924516752980768328035325422746323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 104 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G032082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 793839332255532641958897840915441 : Int) - (Nat.log2 22765644434153587466271376562500 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G032082F03LogDown_exact : rdn (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK) = q11EdgeS000G032082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogArgument = N3.frac (793839332255532641958897840915441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (793839332255532641958897840915441 : Int) * 1 * (728500621892914798920684050000000 : Int) = (793839332255532641958897840915441 : Int) * 22765644434153587466271376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK) = N3.frac (793839332255532641958897840915441) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198126055311 : Int) * 728500621892914798920684050000000 ≤ (793839332255532641958897840915441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725262851475621159572938332889216 rfl
  have hInt18 : (793839332255532641958897840915441 : Int) * 1099511627776 < ((1198126055311 : Int)+1) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3237770417293639347745717110783 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK)) = N3.frac (1198126055311) 1099511627776 := root129_rdn_cert (1198126055311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F03LogDown = N3.frac (1198126055311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198126055311 : Int) * 1099511627776 = (1198126055311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK)) = q11EdgeS000G032082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F03LogUp_exact : rup (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK) = q11EdgeS000G032082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogArgument = N3.frac (793839332255532641958897840915441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (793839332255532641958897840915441 : Int) * 1 * (728500621892914798920684050000000 : Int) = (793839332255532641958897840915441 : Int) * 22765644434153587466271376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK) = N3.frac (793839332255532641958897840915441) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198126055312 : Int)-1) * 728500621892914798920684050000000 < (793839332255532641958897840915441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725262851475621159572938332889215 rfl
  have hInt18 : (793839332255532641958897840915441 : Int) * 1099511627776 ≤ (1198126055312 : Int) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3237770417293639347745717110784 rfl
  have hBridge19 : (rup (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK)) = N3.frac (1198126055312) 1099511627776 := root129_rup_cert (1198126055312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F03LogUp = N3.frac (74882878457) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198126055312 : Int) * 68719476736 = (74882878457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082F03LogArgument / pow2z q11EdgeS000G032082F03LogK)) = q11EdgeS000G032082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F03LogY_exact : logCoordinate q11EdgeS000G032082F03LogDown = q11EdgeS000G032082F03LogY := by
  have hBridge1 : q11EdgeS000G032082F03LogDown = N3.frac (1198126055311) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198126055311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98614427535 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082F03LogDown - (1 : Rat)) = N3.frac (98614427535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198126055311 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297637683087 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082F03LogDown + (1 : Rat)) = N3.frac (2297637683087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98614427535 : Int) * 1099511627776 * (2297637683087 : Int) = (98614427535 : Int) * 1099511627776 * (2297637683087 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082F03LogDown - (1 : Rat)) / (q11EdgeS000G032082F03LogDown + (1 : Rat))) = N3.frac (98614427535) (2297637683087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082F03LogDown = ((q11EdgeS000G032082F03LogDown - (1 : Rat)) / (q11EdgeS000G032082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082F03LogDown = N3.frac (98614427535) (2297637683087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt23 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98614427535 : Int) * 2297637683087 = (98614427535 : Int) * 2297637683087 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082F03LogDown = q11EdgeS000G032082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082F03LogH0 : Rat := ((315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148 : Rat) / 315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373)
def q11EdgeS000G032082F03LogH1 : Rat := ((59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797 : Rat) / 179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951)
def q11EdgeS000G032082F03LogH2 : Rat := ((11343625634806562995837153211380943032028122003560039466001529834928088809568 : Rat) / 56643489739473156412610608989666318926981707714025479361878361087372512498465)
def q11EdgeS000G032082F03LogH3 : Rat := ((307002277654153273599666398841232791644158734750071 : Rat) / 2145936697951446577920925051281835546017061666403597)
def q11EdgeS000G032082F03LogH4 : Rat := ((58158051398017873799931284 : Rat) / 522634753351398347139107331)
def q11EdgeS000G032082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F03LogP1 : Rat := ((9724805318055766176225 : Rat) / 5279138922741397445849569)
def q11EdgeS000G032082F03LogP2 : Rat := ((94571838474085711538237920195510757755250625 : Rat) / 27869307765603202310661364302361500597624177485761)
def q11EdgeS000G032082F03LogP3 : Rat := ((919692717731099642565138185551958508428071359793686341772791390625 : Rat) / 147125947375254951721066516856276153057095344711754491849034704123045487009)
def q11EdgeS000G032082F03LogP4 : Rat := ((8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625 : Rat) / 776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121)
def q11EdgeS000G032082F03LogP5 : Rat := ((86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625 : Rat) / 4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849)
def q11EdgeS000G032082F03LogP6 : Rat := ((845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625 : Rat) / 21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081)
theorem q11EdgeS000G032082F03LogH6_exact : hsum (q11EdgeS000G032082F03LogY ^ 2) 6 0 = q11EdgeS000G032082F03LogH6 := by
  have hBridge1 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt2 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge6 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge8 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082F03LogH5_exact : hsum (q11EdgeS000G032082F03LogY ^ 2) 5 1 = q11EdgeS000G032082F03LogH5 := by
  have hBridge1 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt2 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge6 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge8 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9724805318055766176225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5279138922741397445849569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH6)) = q11EdgeS000G032082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 5 0 q11EdgeS000G032082F03LogH6 q11EdgeS000G032082F03LogH5 q11EdgeS000G032082F03LogH6_exact hBridge32
theorem q11EdgeS000G032082F03LogH4_exact : hsum (q11EdgeS000G032082F03LogY ^ 2) 4 2 = q11EdgeS000G032082F03LogH4 := by
  have hBridge1 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt2 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge6 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge8 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogH4 = N3.frac (58158051398017873799931284) (522634753351398347139107331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58070528150155371904345259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9724805318055766176225 : Int) * (1 : Int) * (58070528150155371904345259 : Int) = (9724805318055766176225 : Int) * 5279138922741397445849569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH5) = N3.frac (9724805318055766176225) (58070528150155371904345259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58070528150155371904345259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522634753351398347139107331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58070528150155371904345259 + (9724805318055766176225 : Int) * 9) * (522634753351398347139107331 : Int) = (58158051398017873799931284 : Int) * 9 * 58070528150155371904345259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH5)) = N3.frac (58158051398017873799931284) (522634753351398347139107331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522634753351398347139107331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522634753351398347139107331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58158051398017873799931284 : Int) * 522634753351398347139107331 = (58158051398017873799931284 : Int) * 522634753351398347139107331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH5)) = q11EdgeS000G032082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 4 1 q11EdgeS000G032082F03LogH5 q11EdgeS000G032082F03LogH4 q11EdgeS000G032082F03LogH5_exact hBridge32
theorem q11EdgeS000G032082F03LogH3_exact : hsum (q11EdgeS000G032082F03LogY ^ 2) 3 3 = q11EdgeS000G032082F03LogH3 := by
  have hBridge1 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt2 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge6 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge8 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogH3 = N3.frac (307002277654153273599666398841232791644158734750071) (2145936697951446577920925051281835546017061666403597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F03LogH4 = N3.frac (58158051398017873799931284) (522634753351398347139107331) := rfl
  have hInt19 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522634753351398347139107331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306562385421635225417275007325976506573865952343371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9724805318055766176225 : Int) * (58158051398017873799931284 : Int) * (306562385421635225417275007325976506573865952343371 : Int) = (62841747502578311770198787893755010041826058100 : Int) * 5279138922741397445849569 * 522634753351398347139107331 := rfl
  have hBridge23 : ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH4) = N3.frac (62841747502578311770198787893755010041826058100) (306562385421635225417275007325976506573865952343371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306562385421635225417275007325976506573865952343371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2145936697951446577920925051281835546017061666403597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306562385421635225417275007325976506573865952343371 + (62841747502578311770198787893755010041826058100 : Int) * 7) * (2145936697951446577920925051281835546017061666403597 : Int) = (307002277654153273599666398841232791644158734750071 : Int) * 7 * 306562385421635225417275007325976506573865952343371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH4)) = N3.frac (307002277654153273599666398841232791644158734750071) (2145936697951446577920925051281835546017061666403597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2145936697951446577920925051281835546017061666403597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2145936697951446577920925051281835546017061666403597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307002277654153273599666398841232791644158734750071 : Int) * 2145936697951446577920925051281835546017061666403597 = (307002277654153273599666398841232791644158734750071 : Int) * 2145936697951446577920925051281835546017061666403597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH4)) = q11EdgeS000G032082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 3 2 q11EdgeS000G032082F03LogH4 q11EdgeS000G032082F03LogH3 q11EdgeS000G032082F03LogH4_exact hBridge32
theorem q11EdgeS000G032082F03LogH2_exact : hsum (q11EdgeS000G032082F03LogY ^ 2) 2 4 = q11EdgeS000G032082F03LogH2 := by
  have hBridge1 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt2 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge6 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge8 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogH2 = N3.frac (11343625634806562995837153211380943032028122003560039466001529834928088809568) (56643489739473156412610608989666318926981707714025479361878361087372512498465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F03LogH3 = N3.frac (307002277654153273599666398841232791644158734750071) (2145936697951446577920925051281835546017061666403597) := rfl
  have hInt19 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2145936697951446577920925051281835546017061666403597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11328697947894631282522121797933263785396341542805095872375672217474502499693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9724805318055766176225 : Int) * (307002277654153273599666398841232791644158734750071 : Int) * (11328697947894631282522121797933263785396341542805095872375672217474502499693 : Int) = (2985537382386342663006282689535849326356092150988718725171523490717261975 : Int) * 5279138922741397445849569 * 2145936697951446577920925051281835546017061666403597 := rfl
  have hBridge23 : ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH3) = N3.frac (2985537382386342663006282689535849326356092150988718725171523490717261975) (11328697947894631282522121797933263785396341542805095872375672217474502499693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11328697947894631282522121797933263785396341542805095872375672217474502499693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56643489739473156412610608989666318926981707714025479361878361087372512498465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11328697947894631282522121797933263785396341542805095872375672217474502499693 + (2985537382386342663006282689535849326356092150988718725171523490717261975 : Int) * 5) * (56643489739473156412610608989666318926981707714025479361878361087372512498465 : Int) = (11343625634806562995837153211380943032028122003560039466001529834928088809568 : Int) * 5 * 11328697947894631282522121797933263785396341542805095872375672217474502499693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH3)) = N3.frac (11343625634806562995837153211380943032028122003560039466001529834928088809568) (56643489739473156412610608989666318926981707714025479361878361087372512498465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56643489739473156412610608989666318926981707714025479361878361087372512498465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56643489739473156412610608989666318926981707714025479361878361087372512498465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11343625634806562995837153211380943032028122003560039466001529834928088809568 : Int) * 56643489739473156412610608989666318926981707714025479361878361087372512498465 = (11343625634806562995837153211380943032028122003560039466001529834928088809568 : Int) * 56643489739473156412610608989666318926981707714025479361878361087372512498465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH3)) = q11EdgeS000G032082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 2 3 q11EdgeS000G032082F03LogH3 q11EdgeS000G032082F03LogH2 q11EdgeS000G032082F03LogH3_exact hBridge32
theorem q11EdgeS000G032082F03LogH1_exact : hsum (q11EdgeS000G032082F03LogY ^ 2) 1 5 = q11EdgeS000G032082F03LogH1 := by
  have hBridge1 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt2 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge6 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge8 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogH1 = N3.frac (59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797) (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F03LogH2 = N3.frac (11343625634806562995837153211380943032028122003560039466001529834928088809568) (56643489739473156412610608989666318926981707714025479361878361087372512498465) := rfl
  have hInt19 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56643489739473156412610608989666318926981707714025479361878361087372512498465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59805770280711143681771644858467980269006446379780151592878396510122446646107017326992099098546682317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9724805318055766176225 : Int) * (11343625634806562995837153211380943032028122003560039466001529834928088809568 : Int) * (59805770280711143681771644858467980269006446379780151592878396510122446646107017326992099098546682317 : Int) = (22062910179880116069880041939566118309822063906100850560413577354614667282351474128676163910824160 : Int) * 5279138922741397445849569 * 56643489739473156412610608989666318926981707714025479361878361087372512498465 := rfl
  have hBridge23 : ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH2) = N3.frac (22062910179880116069880041939566118309822063906100850560413577354614667282351474128676163910824160) (59805770280711143681771644858467980269006446379780151592878396510122446646107017326992099098546682317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59805770280711143681771644858467980269006446379780151592878396510122446646107017326992099098546682317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59805770280711143681771644858467980269006446379780151592878396510122446646107017326992099098546682317 + (22062910179880116069880041939566118309822063906100850560413577354614667282351474128676163910824160 : Int) * 3) * (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 : Int) = (59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797 : Int) * 3 * 59805770280711143681771644858467980269006446379780151592878396510122446646107017326992099098546682317 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH2)) = N3.frac (59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797) (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797 : Int) * 179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 = (59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797 : Int) * 179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH2)) = q11EdgeS000G032082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 1 4 q11EdgeS000G032082F03LogH2 q11EdgeS000G032082F03LogH1 q11EdgeS000G032082F03LogH2_exact hBridge32
theorem q11EdgeS000G032082F03LogH0_exact : hsum (q11EdgeS000G032082F03LogY ^ 2) 0 6 = q11EdgeS000G032082F03LogH0 := by
  have hBridge1 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt2 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge6 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge8 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F03LogH0 = N3.frac (315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148) (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F03LogH1 = N3.frac (59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797) (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951) := rfl
  have hInt19 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9724805318055766176225 : Int) * (59871959011250784029981284984286678623935912571498454144559637242186290647954071749378127590279154797 : Int) * (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) = (194081048465009492194529619878516663580164853980851190899120358909034895865129085485552951527903788123923617463117852033775 : Int) * 5279138922741397445849569 * 179417310842133431045314934575403940807019339139340454778635189530367339938321051980976297295640046951 := rfl
  have hBridge23 : ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH1) = N3.frac (194081048465009492194529619878516663580164853980851190899120358909034895865129085485552951527903788123923617463117852033775) (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 + (194081048465009492194529619878516663580164853980851190899120358909034895865129085485552951527903788123923617463117852033775 : Int) * 1) * (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) = (315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148 : Int) * 1 * 315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH1)) = N3.frac (315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148) (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148 : Int) * 315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 = (315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148 : Int) * 315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F03LogY ^ 2) * q11EdgeS000G032082F03LogH1)) = q11EdgeS000G032082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 0 5 q11EdgeS000G032082F03LogH1 q11EdgeS000G032082F03LogH0 q11EdgeS000G032082F03LogH1_exact hBridge32
theorem q11EdgeS000G032082F03LogP0_exact : (q11EdgeS000G032082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F03LogP0 := by
  have hBridge1 : q11EdgeS000G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082F03LogP1_exact : (q11EdgeS000G032082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F03LogP1 := by
  have hBridge1 : q11EdgeS000G032082F03LogP1 = N3.frac (9724805318055766176225) (5279138922741397445849569) := rfl
  have hBridge2 : q11EdgeS000G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt4 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge8 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge10 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9724805318055766176225 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 1 * 5279138922741397445849569 := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogP0 * (q11EdgeS000G032082F03LogY ^ 2)) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9724805318055766176225 : Int) * 5279138922741397445849569 = (9724805318055766176225 : Int) * 5279138922741397445849569 := rfl
  have hBridge19 : (q11EdgeS000G032082F03LogP0 * (q11EdgeS000G032082F03LogY ^ 2)) = q11EdgeS000G032082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 0 q11EdgeS000G032082F03LogP0 q11EdgeS000G032082F03LogP1 q11EdgeS000G032082F03LogP0_exact hBridge19
theorem q11EdgeS000G032082F03LogP2_exact : (q11EdgeS000G032082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F03LogP2 := by
  have hBridge1 : q11EdgeS000G032082F03LogP2 = N3.frac (94571838474085711538237920195510757755250625) (27869307765603202310661364302361500597624177485761) := rfl
  have hBridge2 : q11EdgeS000G032082F03LogP1 = N3.frac (9724805318055766176225) (5279138922741397445849569) := rfl
  have hBridge3 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt4 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge8 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge10 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge9.trans hBridge8
  have hInt11 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27869307765603202310661364302361500597624177485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9724805318055766176225 : Int) * (9724805318055766176225 : Int) * (27869307765603202310661364302361500597624177485761 : Int) = (94571838474085711538237920195510757755250625 : Int) * 5279138922741397445849569 * 5279138922741397445849569 := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogP1 * (q11EdgeS000G032082F03LogY ^ 2)) = N3.frac (94571838474085711538237920195510757755250625) (27869307765603202310661364302361500597624177485761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27869307765603202310661364302361500597624177485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27869307765603202310661364302361500597624177485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94571838474085711538237920195510757755250625 : Int) * 27869307765603202310661364302361500597624177485761 = (94571838474085711538237920195510757755250625 : Int) * 27869307765603202310661364302361500597624177485761 := rfl
  have hBridge19 : (q11EdgeS000G032082F03LogP1 * (q11EdgeS000G032082F03LogY ^ 2)) = q11EdgeS000G032082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 1 q11EdgeS000G032082F03LogP1 q11EdgeS000G032082F03LogP2 q11EdgeS000G032082F03LogP1_exact hBridge19
theorem q11EdgeS000G032082F03LogP3_exact : (q11EdgeS000G032082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F03LogP3 := by
  have hBridge1 : q11EdgeS000G032082F03LogP3 = N3.frac (919692717731099642565138185551958508428071359793686341772791390625) (147125947375254951721066516856276153057095344711754491849034704123045487009) := rfl
  have hBridge2 : q11EdgeS000G032082F03LogP2 = N3.frac (94571838474085711538237920195510757755250625) (27869307765603202310661364302361500597624177485761) := rfl
  have hBridge3 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt4 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge8 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge10 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge9.trans hBridge8
  have hInt11 : (27869307765603202310661364302361500597624177485761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147125947375254951721066516856276153057095344711754491849034704123045487009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94571838474085711538237920195510757755250625 : Int) * (9724805318055766176225 : Int) * (147125947375254951721066516856276153057095344711754491849034704123045487009 : Int) = (919692717731099642565138185551958508428071359793686341772791390625 : Int) * 27869307765603202310661364302361500597624177485761 * 5279138922741397445849569 := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogP2 * (q11EdgeS000G032082F03LogY ^ 2)) = N3.frac (919692717731099642565138185551958508428071359793686341772791390625) (147125947375254951721066516856276153057095344711754491849034704123045487009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147125947375254951721066516856276153057095344711754491849034704123045487009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147125947375254951721066516856276153057095344711754491849034704123045487009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (919692717731099642565138185551958508428071359793686341772791390625 : Int) * 147125947375254951721066516856276153057095344711754491849034704123045487009 = (919692717731099642565138185551958508428071359793686341772791390625 : Int) * 147125947375254951721066516856276153057095344711754491849034704123045487009 := rfl
  have hBridge19 : (q11EdgeS000G032082F03LogP2 * (q11EdgeS000G032082F03LogY ^ 2)) = q11EdgeS000G032082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 2 q11EdgeS000G032082F03LogP2 q11EdgeS000G032082F03LogP3 q11EdgeS000G032082F03LogP2_exact hBridge19
theorem q11EdgeS000G032082F03LogP4_exact : (q11EdgeS000G032082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F03LogP4 := by
  have hBridge1 : q11EdgeS000G032082F03LogP4 = N3.frac (8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625) (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121) := rfl
  have hBridge2 : q11EdgeS000G032082F03LogP3 = N3.frac (919692717731099642565138185551958508428071359793686341772791390625) (147125947375254951721066516856276153057095344711754491849034704123045487009) := rfl
  have hBridge3 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt4 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge8 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge10 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge9.trans hBridge8
  have hInt11 : (147125947375254951721066516856276153057095344711754491849034704123045487009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919692717731099642565138185551958508428071359793686341772791390625 : Int) * (9724805318055766176225 : Int) * (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 : Int) = (8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625 : Int) * 147125947375254951721066516856276153057095344711754491849034704123045487009 * 5279138922741397445849569 := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogP3 * (q11EdgeS000G032082F03LogY ^ 2)) = N3.frac (8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625) (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625 : Int) * 776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 = (8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625 : Int) * 776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 := rfl
  have hBridge19 : (q11EdgeS000G032082F03LogP3 * (q11EdgeS000G032082F03LogY ^ 2)) = q11EdgeS000G032082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 3 q11EdgeS000G032082F03LogP3 q11EdgeS000G032082F03LogP4 q11EdgeS000G032082F03LogP3_exact hBridge19
theorem q11EdgeS000G032082F03LogP5_exact : (q11EdgeS000G032082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F03LogP5 := by
  have hBridge1 : q11EdgeS000G032082F03LogP5 = N3.frac (86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625) (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849) := rfl
  have hBridge2 : q11EdgeS000G032082F03LogP4 = N3.frac (8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625) (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121) := rfl
  have hBridge3 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt4 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge8 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge10 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge9.trans hBridge8
  have hInt11 : (776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8943832632368558444175196673090878875173623447280020294483137355432292407349756562890625 : Int) * (9724805318055766176225 : Int) * (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 : Int) = (86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625 : Int) * 776698315333910956906125257902181561935148654282859111595823331300291514884506718532364923357749121 * 5279138922741397445849569 := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogP4 * (q11EdgeS000G032082F03LogY ^ 2)) = N3.frac (86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625) (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625 : Int) * 4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 = (86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625 : Int) * 4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 := rfl
  have hBridge19 : (q11EdgeS000G032082F03LogP4 * (q11EdgeS000G032082F03LogY ^ 2)) = q11EdgeS000G032082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 4 q11EdgeS000G032082F03LogP4 q11EdgeS000G032082F03LogP5 q11EdgeS000G032082F03LogP4_exact hBridge19
theorem q11EdgeS000G032082F03LogP6_exact : (q11EdgeS000G032082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F03LogP6 := by
  have hBridge1 : q11EdgeS000G032082F03LogP6 = N3.frac (845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625) (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081) := rfl
  have hBridge2 : q11EdgeS000G032082F03LogP5 = N3.frac (86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625) (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849) := rfl
  have hBridge3 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hInt4 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge8 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge10 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge9.trans hBridge8
  have hInt11 : (4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86977031147058459440612329399517172225027931140231296057570349824096136424979852588248147462040758889150390625 : Int) * (9724805318055766176225 : Int) * (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 : Int) = (845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625 : Int) * 4100298307706920906269615265566316521129020299856090488840034840605617429249918441214716496819585307324266316832515407978849 * 5279138922741397445849569 := rfl
  have hBridge15 : (q11EdgeS000G032082F03LogP5 * (q11EdgeS000G032082F03LogY ^ 2)) = N3.frac (845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625) (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625 : Int) * 21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 = (845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625 : Int) * 21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 := rfl
  have hBridge19 : (q11EdgeS000G032082F03LogP5 * (q11EdgeS000G032082F03LogY ^ 2)) = q11EdgeS000G032082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03LogY ^ 2) 5 q11EdgeS000G032082F03LogP5 q11EdgeS000G032082F03LogP6 q11EdgeS000G032082F03LogP5_exact hBridge19
def q11EdgeS000G032082F03LogPositive : QI := ⟨((3905056846429 : Rat) / 1099511627776), ((3905056846431 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082F03LogPositive_exact : logPos q11EdgeS000G032082F03LogArgument q11EdgeS000G032082F03LogK = q11EdgeS000G032082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082F03LogArgument q11EdgeS000G032082F03LogK q11EdgeS000G032082F03LogDown q11EdgeS000G032082F03LogUp q11EdgeS000G032082F03LogY q11EdgeS000G032082F03LogH0 q11EdgeS000G032082F03LogP6 q11EdgeS000G032082F03LogPositive
    q11EdgeS000G032082F03LogDown_exact q11EdgeS000G032082F03LogUp_exact q11EdgeS000G032082F03LogY_exact q11EdgeS000G032082F03LogH0_exact q11EdgeS000G032082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F03LogDown = N3.frac (1198126055311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082F03LogUp = N3.frac (74882878457) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G032082F03LogY = N3.frac (98614427535) (2297637683087) := rfl
  have hBridge7 : q11EdgeS000G032082F03LogH0 = N3.frac (315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148) (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373) := rfl
  have hBridge8 : q11EdgeS000G032082F03LogP6 = N3.frac (845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625) (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198126055311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198126055310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297637683087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297637683086 rfl
  have hInt15 : (0 : Int) * 2297637683087 ≤ (98614427535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98614427535 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G032082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98614427535 : Int) * (315917050741897919274954905068484888790514727942899818831581803085541576948108849059018723206635972452092430013566804266405148 : Int) * (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 : Int) = (31153979107457810348707320226268907277874748434075333801931652089803779246178906550822854817869025936501125198694942686210939302396950180 : Int) * 2297637683087 * 315722969693432909782760375448606372126934563088918967640682682726632542052243719973533170255108068663968506396103686414371373 := rfl
  have hBridge21 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0) = N3.frac (31153979107457810348707320226268907277874748434075333801931652089803779246178906550822854817869025936501125198694942686210939302396950180) (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31153979107457810348707320226268907277874748434075333801931652089803779246178906550822854817869025936501125198694942686210939302396950180 : Int) * (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 : Int) = (62307958214915620697414640452537814555749496868150667603863304179607558492357813101645709635738051873002250397389885372421878604793900360 : Int) * 1 * 725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) = N3.frac (62307958214915620697414640452537814555749496868150667603863304179607558492357813101645709635738051873002250397389885372421878604793900360) (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49734767282687900978927526991836398237675299290355108786978306421786747133640341523205646295897214004046658471002289879619872573730088363021991543932227765972047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98614427535 : Int) * (845834695047616122871428262060334545169474740507273694614205875771697087922523021388268716694012943733363442710122439674121337890625 : Int) * (49734767282687900978927526991836398237675299290355108786978306421786747133640341523205646295897214004046658471002289879619872573730088363021991543932227765972047 : Int) = (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375 : Int) * 2297637683087 * 21646044391066289417618661076122146245306280767076652424594934562120422807644152282534010410081159475120602640580384949183208135584512545281987766081 := rfl
  have hBridge31 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) = N3.frac (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375) (49734767282687900978927526991836398237675299290355108786978306421786747133640341523205646295897214004046658471002289879619872573730088363021991543932227765972047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297637683087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98614427535 : Int) * (98614427535 : Int) * (5279138922741397445849569 : Int) = (9724805318055766176225 : Int) * 2297637683087 * 2297637683087 := rfl
  have hBridge36 : (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) = N3.frac (9724805318055766176225) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G032082F03LogY ^ 2) = (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogY) := pow_two q11EdgeS000G032082F03LogY
  have hBridge38 : (q11EdgeS000G032082F03LogY ^ 2) = N3.frac (9724805318055766176225) (5279138922741397445849569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5279138922741397445849569 - (9724805318055766176225 : Int) * 1) * (5279138922741397445849569 : Int) = (5269414117423341679673344 : Int) * 1 * 5279138922741397445849569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2)) = N3.frac (5269414117423341679673344) (5279138922741397445849569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49734767282687900978927526991836398237675299290355108786978306421786747133640341523205646295897214004046658471002289879619872573730088363021991543932227765972047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5279138922741397445849569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49643149892723139538679971124979171616762166786047132309091692396912822612636048584583357130401766308305136483535473745720020520917416726273425291565426249039872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5269414117423341679673344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375 : Int) * 5279138922741397445849569 * (49643149892723139538679971124979171616762166786047132309091692396912822612636048584583357130401766308305136483535473745720020520917416726273425291565426249039872 : Int) = (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375 : Int) * 49734767282687900978927526991836398237675299290355108786978306421786747133640341523205646295897214004046658471002289879619872573730088363021991543932227765972047 * (5269414117423341679673344 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))) = N3.frac (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375) (49643149892723139538679971124979171616762166786047132309091692396912822612636048584583357130401766308305136483535473745720020520917416726273425291565426249039872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49643149892723139538679971124979171616762166786047132309091692396912822612636048584583357130401766308305136483535473745720020520917416726273425291565426249039872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375 : Int) * (24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 : Int) = (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375 : Int) * 1 * 49643149892723139538679971124979171616762166786047132309091692396912822612636048584583357130401766308305136483535473745720020520917416726273425291565426249039872 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2)))) = N3.frac (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375) (24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G032082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G032082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G032082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G032082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74882878457 : Int) * 1099511627776 - (1198126055311 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G032082F03LogUp - q11EdgeS000G032082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198126055311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198126055311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198126055311 : Int) = (1 : Int) * 1099511627776 * (1198126055311 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G032082F03LogUp - q11EdgeS000G032082F03LogDown) / q11EdgeS000G032082F03LogDown) = N3.frac (1) (1198126055311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((62307958214915620697414640452537814555749496868150667603863304179607558492357813101645709635738051873002250397389885372421878604793900360 : Int) * 24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 - (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375 : Int) * 725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451) * (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) = (164163217322750017254560675079487227221853439839999322642912262558838547580522971442748227280093940565738956167176512067191242203686990853764851240967485228330045 : Int) * 725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 * 24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) = N3.frac (164163217322750017254560675079487227221853439839999322642912262558838547580522971442748227280093940565738956167176512067191242203686990853764851240967485228330045) (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G032082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((164163217322750017254560675079487227221853439839999322642912262558838547580522971442748227280093940565738956167176512067191242203686990853764851240967485228330045 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072) * (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 : Int) = (647362711277674739258852464153388089055312123274831252434094263364698648043822658500904616621067185188477239321936063770237032838681047778207783604018046099324726337740309624237 : Int) * 1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) + ((q11EdgeS000G032082F03LogK : Rat) * L2.lo)) = N3.frac (647362711277674739258852464153388089055312123274831252434094263364698648043822658500904616621067185188477239321936063770237032838681047778207783604018046099324726337740309624237) (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((62307958214915620697414640452537814555749496868150667603863304179607558492357813101645709635738051873002250397389885372421878604793900360 : Int) * 24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 + (83411504241361963523402118470899850802472351091767470897944325117859234680906170187062680461529184208145801582955493338221047690212288818359375 : Int) * 725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451) * (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) = (164163217322750030099932328249229609825779684358576346223654330691029065863949039593070368139644149373391747242670880121644685978832964939806195533659963255673795 : Int) * 725416992583766309512538245541046183096794465803284406773426085862983509710534356869834778266288407611879906594679614337335840079299068451 * 24821574946361569769339985562489585808381083393023566154545846198456411306318024292291678565200883154152568241767736872860010260458708363136712645782713124519936 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) = N3.frac (164163217322750030099932328249229609825779684358576346223654330691029065863949039593070368139644149373391747242670880121644685978832964939806195533659963255673795) (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198126055311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((164163217322750030099932328249229609825779684358576346223654330691029065863949039593070368139644149373391747242670880121644685978832964939806195533659963255673795 : Int) * 1198126055311 + (1 : Int) * 1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072) * (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) = (164163217324345238936596623079239448144652266083773842662980485902026122335324298274001718406237600023799232831149314251515372018475461013999744613007322169463747 : Int) * 1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 * 1198126055311 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) + ((q11EdgeS000G032082F03LogUp - q11EdgeS000G032082F03LogDown) / q11EdgeS000G032082F03LogDown)) = N3.frac (164163217324345238936596623079239448144652266083773842662980485902026122335324298274001718406237600023799232831149314251515372018475461013999744613007322169463747) (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G032082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((164163217324345238936596623079239448144652266083773842662980485902026122335324298274001718406237600023799232831149314251515372018475461013999744613007322169463747 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072) * (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 : Int) = (647362711277826871454477030646813594243681370776713138969385452601292051643018279764185409761390452058078734388729042266661981396331523171148876793478460953464181786713616714323 : Int) * 1911261270869840872239178888311698107245343421262814593900030157281143670586487870506459249520468002869747754616115739210220790055320543961526873725268910588035072 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) + ((q11EdgeS000G032082F03LogUp - q11EdgeS000G032082F03LogDown) / q11EdgeS000G032082F03LogDown)) + ((q11EdgeS000G032082F03LogK : Rat) * L2.hi)) = N3.frac (647362711277826871454477030646813594243681370776713138969385452601292051643018279764185409761390452058078734388729042266661981396331523171148876793478460953464181786713616714323) (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905056846429 : Int) * 182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 ≤ (647362711277674739258852464153388089055312123274831252434094263364698648043822658500904616621067185188477239321936063770237032838681047778207783604018046099324726337740309624237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131864448551349616590499462155773801727170335782217825024825411387676443998417040003925434118244728548625903142054511410477043723837612757250977177304243185786976515062772006912 rfl
  have hInt114 : (647362711277674739258852464153388089055312123274831252434094263364698648043822658500904616621067185188477239321936063770237032838681047778207783604018046099324726337740309624237 : Int) * 1099511627776 < ((3905056846429 : Int)+1) * 182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50407630045703994424742054750172749333062152970415707871219334751958992115559235488405045457910743526812382172134993137616827398076349031072127082689206081413023484937227993087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) + ((q11EdgeS000G032082F03LogK : Rat) * L2.lo))) = N3.frac (3905056846429) 1099511627776 := root129_rdn_cert (3905056846429 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905056846431 : Int)-1) * 182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 < (647362711277826871454477030646813594243681370776713138969385452601292051643018279764185409761390452058078734388729042266661981396331523171148876793478460953464181786713616714323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116863488002599975735883557108832074401312534737336639806444641663755627325903088384764893183681029805969248439425192101720749954818243793456176308433066325460763109442503835647 rfl
  have hInt118 : (647362711277826871454477030646813594243681370776713138969385452601292051643018279764185409761390452058078734388729042266661981396331523171148876793478460953464181786713616714323 : Int) * 1099511627776 ≤ (3905056846431 : Int) * 182272078597053611015241516905946551060232488752633532896044746139635436113976275492330479576155472075438285314189504548093871121913961788323104259993449267200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65408590594453635279357959797114476658919954015296893089600104475879808788073187107565586392474442269469036874764312446373121167095717994866927951560382941739236890557496164352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) + ((q11EdgeS000G032082F03LogUp - q11EdgeS000G032082F03LogDown) / q11EdgeS000G032082F03LogDown)) + ((q11EdgeS000G032082F03LogK : Rat) * L2.hi))) = N3.frac (3905056846431) 1099511627776 := root129_rup_cert (3905056846431 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G032082F03LogPositive.lo = N3.frac (3905056846429) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G032082F03LogPositive.hi = N3.frac (3905056846431) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905056846429 : Int) * 1099511627776 = (3905056846429 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) + ((q11EdgeS000G032082F03LogK : Rat) * L2.lo))) = q11EdgeS000G032082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905056846431 : Int) * 1099511627776 = (3905056846431 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G032082F03LogY * q11EdgeS000G032082F03LogP6) / ((1 : Rat) - (q11EdgeS000G032082F03LogY ^ 2))))) + ((q11EdgeS000G032082F03LogUp - q11EdgeS000G032082F03LogDown) / q11EdgeS000G032082F03LogDown)) + ((q11EdgeS000G032082F03LogK : Rat) * L2.hi))) = q11EdgeS000G032082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G032082F03LogValue : QI := ⟨((3905056846429 : Rat) / 1099511627776), ((3905056846431 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082F03LogValue_exact : logI q11EdgeS000G032082F03LogArgument = q11EdgeS000G032082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082F03LogArgument q11EdgeS000G032082F03LogK q11EdgeS000G032082F03LogPositive q11EdgeS000G032082F03LogValue q11EdgeS000G032082F03LogK_exact q11EdgeS000G032082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F03LogArgument = N3.frac (793839332255532641958897840915441) (22765644434153587466271376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22765644434153587466271376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22765644434153587466271376562499 rfl
  have hInt7 : (0 : Int) * 22765644434153587466271376562500 < (793839332255532641958897840915441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793839332255532641958897840915440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F03LogPositive.lo = N3.frac (3905056846429) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G032082F03LogPositive.hi = N3.frac (3905056846431) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082F03LogValue.lo = N3.frac (3905056846429) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G032082F03LogValue.hi = N3.frac (3905056846431) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905056846429 : Int) * 1099511627776 = (3905056846429 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G032082F03LogPositive.lo = q11EdgeS000G032082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905056846431 : Int) * 1099511627776 = (3905056846431 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082F03LogPositive.hi = q11EdgeS000G032082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082F03AtanMagnitude : Rat := ((9391279713258757 : Rat) / 90750195312500)
def q11EdgeS000G032082F03AtanReduced : Rat := ((90750195312500 : Rat) / 9391279713258757)
def q11EdgeS000G032082F03AtanRatio : Rat := ((90750195312500 : Rat) / 9391279713258757)
def q11EdgeS000G032082F03AtanDown : Rat := ((5312422695 : Rat) / 549755813888)
def q11EdgeS000G032082F03AtanUp : Rat := ((10624845391 : Rat) / 1099511627776)
def q11EdgeS000G032082F03AtanIndex : Nat := 0
theorem q11EdgeS000G032082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082F03AtanArgument = q11EdgeS000G032082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082F03AtanArgument = N3.frac (9391279713258757) (90750195312500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt5 : (0 : Int) * 90750195312500 ≤ (9391279713258757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9391279713258757 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082F03AtanMagnitude = N3.frac (9391279713258757) (90750195312500) := rfl
  have hInt8 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9391279713258757 : Int) * 90750195312500 = (9391279713258757 : Int) * 90750195312500 := rfl
  have hBridge11 : q11EdgeS000G032082F03AtanArgument = q11EdgeS000G032082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082F03AtanMagnitude = q11EdgeS000G032082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G032082F03AtanMagnitude = N3.frac (9391279713258757) (90750195312500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt5 : (1 : Int) * 90750195312500 < (9391279713258757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9300529517946256 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (90750195312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 90750195312500 * (9391279713258757 : Int) = (90750195312500 : Int) * 1 * (9391279713258757 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082F03AtanMagnitude) = N3.frac (90750195312500) (9391279713258757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082F03AtanReduced = N3.frac (90750195312500) (9391279713258757) := rfl
  have hInt14 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (90750195312500 : Int) * 9391279713258757 = (90750195312500 : Int) * 9391279713258757 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082F03AtanMagnitude) = q11EdgeS000G032082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082F03AtanIndex_exact : atIdx q11EdgeS000G032082F03AtanReduced = q11EdgeS000G032082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G032082F03AtanReduced = N3.frac (90750195312500) (9391279713258757) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9391279713258757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9391279713258756 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (90750195312500 : Int) * 8 < (1 : Int) * 9391279713258757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8665278150758756 rfl
  have hBridge13 : q11EdgeS000G032082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082F03AtanIndex]
theorem q11EdgeS000G032082F03AtanRatio_exact : (q11EdgeS000G032082F03AtanReduced - (q11EdgeS000G032082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082F03AtanReduced * ((q11EdgeS000G032082F03AtanIndex : Rat) / 4)) = q11EdgeS000G032082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G032082F03AtanReduced = N3.frac (90750195312500) (9391279713258757) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((90750195312500 : Int) * 1 - (0 : Int) * 9391279713258757) * (9391279713258757 : Int) = (90750195312500 : Int) * 9391279713258757 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082F03AtanReduced - ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (90750195312500) (9391279713258757) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90750195312500 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9391279713258757 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082F03AtanReduced * ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082F03AtanReduced * ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (90750195312500 : Int) * 1 * (9391279713258757 : Int) = (90750195312500 : Int) * 9391279713258757 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F03AtanReduced - ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F03AtanReduced * ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (90750195312500) (9391279713258757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082F03AtanRatio = N3.frac (90750195312500) (9391279713258757) := rfl
  have hInt35 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9391279713258757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (90750195312500 : Int) * 9391279713258757 = (90750195312500 : Int) * 9391279713258757 := rfl
  have hBridge38 : ((q11EdgeS000G032082F03AtanReduced - ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F03AtanReduced * ((q11EdgeS000G032082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082F03AtanDown_exact : rdn q11EdgeS000G032082F03AtanRatio = q11EdgeS000G032082F03AtanDown := by
  have hBridge1 : q11EdgeS000G032082F03AtanRatio = N3.frac (90750195312500) (9391279713258757) := rfl
  have hInt2 : 0 < (9391279713258757 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10624845390 : Int) * 9391279713258757 ≤ (90750195312500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1418973811419770 rfl
  have hInt4 : (90750195312500 : Int) * 1099511627776 < ((10624845390 : Int)+1) * 9391279713258757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7972305901838986 rfl
  have hBridge5 : (rdn q11EdgeS000G032082F03AtanRatio) = N3.frac (10624845390) 1099511627776 := root129_rdn_cert (10624845390 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10624845390 : Int) * 549755813888 = (5312422695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082F03AtanRatio) = q11EdgeS000G032082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082F03AtanUp_exact : rup q11EdgeS000G032082F03AtanRatio = q11EdgeS000G032082F03AtanUp := by
  have hBridge1 : q11EdgeS000G032082F03AtanRatio = N3.frac (90750195312500) (9391279713258757) := rfl
  have hInt2 : 0 < (9391279713258757 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10624845391 : Int)-1) * 9391279713258757 < (90750195312500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1418973811419769 rfl
  have hInt4 : (90750195312500 : Int) * 1099511627776 ≤ (10624845391 : Int) * 9391279713258757 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7972305901838987 rfl
  have hBridge5 : (rup q11EdgeS000G032082F03AtanRatio) = N3.frac (10624845391) 1099511627776 := root129_rup_cert (10624845391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F03AtanUp = N3.frac (10624845391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10624845391 : Int) * 1099511627776 = (10624845391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082F03AtanRatio) = q11EdgeS000G032082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082F03AtanH0 : Rat := ((194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G032082F03AtanH1 : Rat := ((642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G032082F03AtanH2 : Rat := ((2125596101096591942113398025274795018898830244063431042119773072275709293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G032082F03AtanH3 : Rat := ((1004709406404870614629891382411758993113894200871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G032082F03AtanH4 : Rat := ((3324292007426217070874759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G032082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F03AtanP1 : Rat := ((28221834890351063025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082F03AtanP2 : Rat := ((796471964578236597555191129747522150625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082F03AtanP3 : Rat := ((22477900279120533600770510315230570524018792918702918140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082F03AtanP4 : Rat := ((634367590359115773357278917762979651291417700669372821324792976925025187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082F03AtanP5 : Rat := ((17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082F03AtanP6 : Rat := ((505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082F03AtanH6_exact : hsum (-q11EdgeS000G032082F03AtanDown ^ 2) 6 0 = q11EdgeS000G032082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge8 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (-28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082F03AtanH5_exact : hsum (-q11EdgeS000G032082F03AtanDown ^ 2) 5 1 = q11EdgeS000G032082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge8 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (-28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-28221834890351063025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH6)) = q11EdgeS000G032082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F03AtanDown ^ 2) 5 0 q11EdgeS000G032082F03AtanH6 q11EdgeS000G032082F03AtanH5 q11EdgeS000G032082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a908edf4974e31ad : q11EdgeS000G032082F03AtanH4 = N3.frac (3324292007426217070874759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanH4_exact : hsum (-q11EdgeS000G032082F03AtanDown ^ 2) 4 2 = q11EdgeS000G032082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge8 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (-28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F03AtanH4 = N3.frac (3324292007426217070874759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a908edf4974e31ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28221834890351063025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-28221834890351063025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH5) = N3.frac (-28221834890351063025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-28221834890351063025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324292007426217070874759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH5)) = N3.frac (3324292007426217070874759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324292007426217070874759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324292007426217070874759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH5)) = q11EdgeS000G032082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F03AtanDown ^ 2) 4 1 q11EdgeS000G032082F03AtanH5 q11EdgeS000G032082F03AtanH4 q11EdgeS000G032082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51e9ed5733620263 : q11EdgeS000G032082F03AtanH3 = N3.frac (1004709406404870614629891382411758993113894200871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanH3_exact : hsum (-q11EdgeS000G032082F03AtanDown ^ 2) 3 3 = q11EdgeS000G032082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge8 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (-28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F03AtanH3 = N3.frac (1004709406404870614629891382411758993113894200871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51e9ed5733620263
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F03AtanH4 = N3.frac (3324292007426217070874759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a908edf4974e31ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28221834890351063025 : Int) * (3324292007426217070874759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-10424180017877376448848582955083271365631775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH4) = N3.frac (-10424180017877376448848582955083271365631775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-10424180017877376448848582955083271365631775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004709406404870614629891382411758993113894200871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH4)) = N3.frac (1004709406404870614629891382411758993113894200871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004709406404870614629891382411758993113894200871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004709406404870614629891382411758993113894200871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH4)) = q11EdgeS000G032082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F03AtanDown ^ 2) 3 2 q11EdgeS000G032082F03AtanH4 q11EdgeS000G032082F03AtanH3 q11EdgeS000G032082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdfea8a3ba2aacdf : q11EdgeS000G032082F03AtanH2 = N3.frac (2125596101096591942113398025274795018898830244063431042119773072275709293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanH2_exact : hsum (-q11EdgeS000G032082F03AtanDown ^ 2) 2 4 = q11EdgeS000G032082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge8 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (-28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F03AtanH2 = N3.frac (2125596101096591942113398025274795018898830244063431042119773072275709293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdfea8a3ba2aacdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F03AtanH3 = N3.frac (1004709406404870614629891382411758993113894200871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51e9ed5733620263
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-28221834890351063025 : Int) * (1004709406404870614629891382411758993113894200871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-28354742980340883301356061305764091222263873009603374056877730894775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH3) = N3.frac (-28354742980340883301356061305764091222263873009603374056877730894775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-28354742980340883301356061305764091222263873009603374056877730894775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125596101096591942113398025274795018898830244063431042119773072275709293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH3)) = N3.frac (2125596101096591942113398025274795018898830244063431042119773072275709293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125596101096591942113398025274795018898830244063431042119773072275709293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125596101096591942113398025274795018898830244063431042119773072275709293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH3)) = q11EdgeS000G032082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F03AtanDown ^ 2) 2 3 q11EdgeS000G032082F03AtanH3 q11EdgeS000G032082F03AtanH2 q11EdgeS000G032082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00fb0878a01f2507 : q11EdgeS000G032082F03AtanH1 = N3.frac (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanH1_exact : hsum (-q11EdgeS000G032082F03AtanDown ^ 2) 1 5 = q11EdgeS000G032082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge8 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (-28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F03AtanH1 = N3.frac (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_00fb0878a01f2507
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F03AtanH2 = N3.frac (2125596101096591942113398025274795018898830244063431042119773072275709293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bdfea8a3ba2aacdf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-28221834890351063025 : Int) * (2125596101096591942113398025274795018898830244063431042119773072275709293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-11997644441744396785841586422109253261147842551537221814409453528711714834350257381684238265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH2) = N3.frac (-11997644441744396785841586422109253261147842551537221814409453528711714834350257381684238265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-11997644441744396785841586422109253261147842551537221814409453528711714834350257381684238265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH2)) = N3.frac (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH2)) = q11EdgeS000G032082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F03AtanDown ^ 2) 1 4 q11EdgeS000G032082F03AtanH2 q11EdgeS000G032082F03AtanH1 q11EdgeS000G032082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b2b0edf899d878f0 : q11EdgeS000G032082F03AtanH0 = N3.frac (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanH0_exact : hsum (-q11EdgeS000G032082F03AtanDown ^ 2) 0 6 = q11EdgeS000G032082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge8 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (-28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F03AtanH0 = N3.frac (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2b0edf899d878f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F03AtanH1 = N3.frac (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_00fb0878a01f2507
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-28221834890351063025 : Int) * (642428857714761002530020097799544269210561276087432354295190380242190891750455239664449012496597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-6043507050407606915783246017726870730583491610912565036831319799697723612227311541076940465022069558718216048341975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH1) = N3.frac (-6043507050407606915783246017726870730583491610912565036831319799697723612227311541076940465022069558718216048341975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-6043507050407606915783246017726870730583491610912565036831319799697723612227311541076940465022069558718216048341975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH1)) = N3.frac (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F03AtanDown ^ 2)) * q11EdgeS000G032082F03AtanH1)) = q11EdgeS000G032082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F03AtanDown ^ 2) 0 5 q11EdgeS000G032082F03AtanH1 q11EdgeS000G032082F03AtanH0 q11EdgeS000G032082F03AtanH1_exact hBridge33
theorem q11EdgeS000G032082F03AtanP0_exact : (q11EdgeS000G032082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_752dfdacdacebfc1 : q11EdgeS000G032082F03AtanP1 = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanP1_exact : (q11EdgeS000G032082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G032082F03AtanP1 = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_752dfdacdacebfc1
  have hBridge2 : q11EdgeS000G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge10 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (28221834890351063025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03AtanP0 * (q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28221834890351063025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (28221834890351063025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F03AtanP0 * (q11EdgeS000G032082F03AtanDown ^ 2)) = q11EdgeS000G032082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03AtanDown ^ 2) 0 q11EdgeS000G032082F03AtanP0 q11EdgeS000G032082F03AtanP1 q11EdgeS000G032082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9ba7573fdd9180d : q11EdgeS000G032082F03AtanP2 = N3.frac (796471964578236597555191129747522150625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanP2_exact : (q11EdgeS000G032082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G032082F03AtanP2 = N3.frac (796471964578236597555191129747522150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9ba7573fdd9180d
  have hBridge2 : q11EdgeS000G032082F03AtanP1 = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_752dfdacdacebfc1
  have hBridge3 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge10 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28221834890351063025 : Int) * (28221834890351063025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (796471964578236597555191129747522150625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03AtanP1 * (q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (796471964578236597555191129747522150625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796471964578236597555191129747522150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (796471964578236597555191129747522150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F03AtanP1 * (q11EdgeS000G032082F03AtanDown ^ 2)) = q11EdgeS000G032082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03AtanDown ^ 2) 1 q11EdgeS000G032082F03AtanP1 q11EdgeS000G032082F03AtanP2 q11EdgeS000G032082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df6c79e8dc866b30 : q11EdgeS000G032082F03AtanP3 = N3.frac (22477900279120533600770510315230570524018792918702918140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanP3_exact : (q11EdgeS000G032082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G032082F03AtanP3 = N3.frac (22477900279120533600770510315230570524018792918702918140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df6c79e8dc866b30
  have hBridge2 : q11EdgeS000G032082F03AtanP2 = N3.frac (796471964578236597555191129747522150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9ba7573fdd9180d
  have hBridge3 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge10 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (796471964578236597555191129747522150625 : Int) * (28221834890351063025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22477900279120533600770510315230570524018792918702918140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03AtanP2 * (q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (22477900279120533600770510315230570524018792918702918140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22477900279120533600770510315230570524018792918702918140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22477900279120533600770510315230570524018792918702918140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F03AtanP2 * (q11EdgeS000G032082F03AtanDown ^ 2)) = q11EdgeS000G032082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03AtanDown ^ 2) 2 q11EdgeS000G032082F03AtanP2 q11EdgeS000G032082F03AtanP3 q11EdgeS000G032082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_43c0ff8402695d70 : q11EdgeS000G032082F03AtanP4 = N3.frac (634367590359115773357278917762979651291417700669372821324792976925025187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanP4_exact : (q11EdgeS000G032082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G032082F03AtanP4 = N3.frac (634367590359115773357278917762979651291417700669372821324792976925025187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43c0ff8402695d70
  have hBridge2 : q11EdgeS000G032082F03AtanP3 = N3.frac (22477900279120533600770510315230570524018792918702918140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df6c79e8dc866b30
  have hBridge3 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge10 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22477900279120533600770510315230570524018792918702918140625 : Int) * (28221834890351063025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (634367590359115773357278917762979651291417700669372821324792976925025187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03AtanP3 * (q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (634367590359115773357278917762979651291417700669372821324792976925025187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634367590359115773357278917762979651291417700669372821324792976925025187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (634367590359115773357278917762979651291417700669372821324792976925025187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F03AtanP3 * (q11EdgeS000G032082F03AtanDown ^ 2)) = q11EdgeS000G032082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03AtanDown ^ 2) 3 q11EdgeS000G032082F03AtanP3 q11EdgeS000G032082F03AtanP4 q11EdgeS000G032082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_495a1a7b38d27141 : q11EdgeS000G032082F03AtanP5 = N3.frac (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanP5_exact : (q11EdgeS000G032082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G032082F03AtanP5 = N3.frac (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_495a1a7b38d27141
  have hBridge2 : q11EdgeS000G032082F03AtanP4 = N3.frac (634367590359115773357278917762979651291417700669372821324792976925025187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43c0ff8402695d70
  have hBridge3 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge10 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634367590359115773357278917762979651291417700669372821324792976925025187890625 : Int) * (28221834890351063025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03AtanP4 * (q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F03AtanP4 * (q11EdgeS000G032082F03AtanDown ^ 2)) = q11EdgeS000G032082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03AtanDown ^ 2) 4 q11EdgeS000G032082F03AtanP4 q11EdgeS000G032082F03AtanP5 q11EdgeS000G032082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7eda4a318a89651f : q11EdgeS000G032082F03AtanP6 = N3.frac (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanP6_exact : (q11EdgeS000G032082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G032082F03AtanP6 = N3.frac (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7eda4a318a89651f
  have hBridge2 : q11EdgeS000G032082F03AtanP5 = N3.frac (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_495a1a7b38d27141
  have hBridge3 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5312422695 : Int) * (5312422695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28221834890351063025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F03AtanDown ^ 2) = (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanDown) := pow_two q11EdgeS000G032082F03AtanDown
  have hBridge10 : (q11EdgeS000G032082F03AtanDown ^ 2) = N3.frac (28221834890351063025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17903017394904824167317218616504720615814763491710292497817313005716707091718500669568326181640625 : Int) * (28221834890351063025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F03AtanP5 * (q11EdgeS000G032082F03AtanDown ^ 2)) = N3.frac (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F03AtanP5 * (q11EdgeS000G032082F03AtanDown ^ 2)) = q11EdgeS000G032082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F03AtanDown ^ 2) 5 q11EdgeS000G032082F03AtanP5 q11EdgeS000G032082F03AtanP6 q11EdgeS000G032082F03AtanP5_exact hBridge19
def q11EdgeS000G032082F03AtanSeries : QI := ⟨((4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Rat) / (1001 * 2 ^ 507)), ((4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G032082F03AtanShifted : QI := ⟨((4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Rat) / (1001 * 2 ^ 507)), ((4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G032082F03AtanPositive : QI := ⟨((62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G032082F03AtanValue : QI := ⟨((1716484311479 : Rat) / 1099511627776), ((1716484311481 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_100573ad8af477e9 : q11EdgeS000G032082F03AtanSeries.lo = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ae36455f981df6d : q11EdgeS000G032082F03AtanSeries.hi = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanSeries_exact : atser q11EdgeS000G032082F03AtanRatio = q11EdgeS000G032082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082F03AtanRatio q11EdgeS000G032082F03AtanDown q11EdgeS000G032082F03AtanUp q11EdgeS000G032082F03AtanH0 q11EdgeS000G032082F03AtanP6 q11EdgeS000G032082F03AtanSeries
    q11EdgeS000G032082F03AtanDown_exact q11EdgeS000G032082F03AtanUp_exact q11EdgeS000G032082F03AtanH0_exact q11EdgeS000G032082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F03AtanDown = N3.frac (5312422695) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082F03AtanUp = N3.frac (10624845391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082F03AtanH0 = N3.frac (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2b0edf899d878f0
  have hBridge7 : q11EdgeS000G032082F03AtanP6 = N3.frac (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7eda4a318a89651f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5312422695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5312422695 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (5312422695 : Int) * (194167043028781585951195326367490001960702371633242808614612358576323219166326026581508427163607842208336344520183647273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (1031497406007140835405223214172585796601629777204763312929808202328337359154649363380778635797704779027544914822362493340960060735 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanH0) = N3.frac (1031497406007140835405223214172585796601629777204763312929808202328337359154649363380778635797704779027544914822362493340960060735) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5312422695 : Int) * (505256000958086962357791185208301943027199840233615552298065270738705085458130361739569398365449050099919707275390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2684133446274682922613140602371531544550293433557433361933201348863616310899686205973848151404107437617005470607541771240234375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanP6) = N3.frac (2684133446274682922613140602371531544550293433557433361933201348863616310899686205973848151404107437617005470607541771240234375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2684133446274682922613140602371531544550293433557433361933201348863616310899686205973848151404107437617005470607541771240234375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2684133446274682922613140602371531544550293433557433361933201348863616310899686205973848151404107437617005470607541771240234375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanP6) / (13 : Rat)) = N3.frac (2684133446274682922613140602371531544550293433557433361933201348863616310899686205973848151404107437617005470607541771240234375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1031497406007140835405223214172585796601629777204763312929808202328337359154649363380778635797704779027544914822362493340960060735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2684133446274682922613140602371531544550293433557433361933201348863616310899686205973848151404107437617005470607541771240234375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanH0) - ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanP6) / (13 : Rat))) = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1031497406007140835405223214172585796601629777204763312929808202328337359154649363380778635797704779027544914822362493340960060735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2684133446274682922613140602371531544550293433557433361933201348863616310899686205973848151404107437617005470607541771240234375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4052762502709526624383085684002007065025692633251536353342490053215312003704232755074480409293074926274544602410319941550959671224134667347754643401744795 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanH0) + ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanP6) / (13 : Rat))) = N3.frac (4052762502709526624383085684002007065025692633251536353342490053215312003704232755074480409293074926274544602410319941550959671224134667347754643401744795) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10624845391 : Int) * 549755813888 - (5312422695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082F03AtanUp - q11EdgeS000G032082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((4052762502709526624383085684002007065025692633251536353342490053215312003704232755074480409293074926274544602410319941550959671224134667347754643401744795 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanH0) + ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F03AtanUp - q11EdgeS000G032082F03AtanDown)) = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082F03AtanSeries.lo = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_100573ad8af477e9
  have hBridge52 : q11EdgeS000G032082F03AtanSeries.hi = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ae36455f981df6d
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanH0) - ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanP6) / (13 : Rat))) = q11EdgeS000G032082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanH0) + ((q11EdgeS000G032082F03AtanDown * q11EdgeS000G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F03AtanUp - q11EdgeS000G032082F03AtanDown)) = q11EdgeS000G032082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9897cdf5d5961d82 : q11EdgeS000G032082F03AtanShifted.lo = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd61d8fa23ae8283 : q11EdgeS000G032082F03AtanShifted.hi = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanShifted_exact : atanS q11EdgeS000G032082F03AtanReduced = q11EdgeS000G032082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082F03AtanReduced q11EdgeS000G032082F03AtanRatio q11EdgeS000G032082F03AtanIndex q11EdgeS000G032082F03AtanSeries q11EdgeS000G032082F03AtanShifted
    q11EdgeS000G032082F03AtanIndex_exact q11EdgeS000G032082F03AtanRatio_exact q11EdgeS000G032082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F03AtanSeries.lo = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_100573ad8af477e9
  have hBridge5 : q11EdgeS000G032082F03AtanSeries.hi = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ae36455f981df6d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082F03AtanSeries.lo) = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082F03AtanSeries.hi) = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082F03AtanShifted.lo = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9897cdf5d5961d82
  have hBridge17 : q11EdgeS000G032082F03AtanShifted.hi = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd61d8fa23ae8283
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082F03AtanSeries.lo) = q11EdgeS000G032082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082F03AtanSeries.hi) = q11EdgeS000G032082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_227ec2c04f0645f2 : q11EdgeS000G032082F03AtanPositive.lo = N3.frac (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c344c40e71cf8c2f : q11EdgeS000G032082F03AtanPositive.hi = N3.frac (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F03AtanPositive_exact : atanP q11EdgeS000G032082F03AtanMagnitude = q11EdgeS000G032082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082F03AtanMagnitude q11EdgeS000G032082F03AtanReduced q11EdgeS000G032082F03AtanShifted q11EdgeS000G032082F03AtanPositive
    q11EdgeS000G032082F03AtanReduced_exact q11EdgeS000G032082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F03AtanMagnitude = N3.frac (9391279713258757) (90750195312500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt7 : (1 : Int) * 90750195312500 < (9391279713258757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9300529517946256 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082F03AtanShifted.lo = N3.frac (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9897cdf5d5961d82
  have hBridge24 : q11EdgeS000G032082F03AtanShifted.hi = N3.frac (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd61d8fa23ae8283
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (4052762503090980518287664324579763269496268740680045476976234697015362799185799785171963976888341821924758892343301723539793659202448073555636427287437723 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F03AtanShifted.hi) = N3.frac (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (4052762502709526624383085270645456338724522550827883588126632192470123235859495017361472684296163047722868882437704625318414278205292193786321872405651045 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F03AtanShifted.lo) = N3.frac (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082F03AtanPositive.lo = N3.frac (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_227ec2c04f0645f2
  have hBridge46 : q11EdgeS000G032082F03AtanPositive.hi = N3.frac (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c344c40e71cf8c2f
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F03AtanShifted.hi) = q11EdgeS000G032082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F03AtanShifted.lo) = q11EdgeS000G032082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082F03AtanValue_exact : atanI q11EdgeS000G032082F03AtanArgument = q11EdgeS000G032082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082F03AtanArgument q11EdgeS000G032082F03AtanMagnitude q11EdgeS000G032082F03AtanPositive q11EdgeS000G032082F03AtanValue
    q11EdgeS000G032082F03AtanMagnitude_exact q11EdgeS000G032082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F03AtanArgument = N3.frac (9391279713258757) (90750195312500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90750195312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90750195312499 rfl
  have hInt7 : (0 : Int) * 90750195312500 ≤ (9391279713258757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9391279713258757 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F03AtanPositive.lo = N3.frac (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_227ec2c04f0645f2
  have hBridge10 : q11EdgeS000G032082F03AtanPositive.hi = N3.frac (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c344c40e71cf8c2f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716484311479 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 125179340917196097667783091075725242599253810610186583828364500144215034734327972381721315553678946735303405764859415535554631259045889081216839562931749133473697234944 rfl
  have hInt13 : (62442743724802529964536995249984785032785928320359683455641917794069202489626263777428260875481246159694104061384844002799569619760188884334753224912627391748768906608469 : Int) * 1099511627776 < ((1716484311479 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39873160484571549164578345894818155999696384471727555777899841792143747980415564965095736721778230981341327097307499362299241191524539052891217927489868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G032082F03AtanPositive.lo) = N3.frac (1716484311479) 1099511627776 := root129_rdn_cert (1716484311479 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716484311481 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125179560810438090547326919573543673520853540083075336893429117024040365381126047611626973563701331003523494183366665040046031619430336688140374167303023354471207927807 rfl
  have hInt17 : (62442743724838908242887982113404975010277020624325041713863131331754813126343190404574752731857977029086719204383850687814153534165690818735374591233746957350659889037483 : Int) * 1099511627776 ≤ (1716484311481 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39873160264678307171698802066320337568774784742254667024834777175263922649768766889865831063768208597073107008888992112794749791164154605284294392885496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G032082F03AtanPositive.hi) = N3.frac (1716484311481) 1099511627776 := root129_rup_cert (1716484311481 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082F03AtanValue.lo = N3.frac (1716484311479) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082F03AtanValue.hi = N3.frac (1716484311481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716484311479 : Int) * 1099511627776 = (1716484311479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082F03AtanPositive.lo) = q11EdgeS000G032082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716484311481 : Int) * 1099511627776 = (1716484311481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082F03AtanPositive.hi) = q11EdgeS000G032082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082F03 : EV := ⟨⟨((5134845531617 : Rat) / 1099511627776), ((641855691453 : Rat) / 137438953472)⟩, ⟨((3905056846429 : Rat) / 2199023255552), ((3905056846431 : Rat) / 2199023255552)⟩, ⟨((1716484311479 : Rat) / 1099511627776), ((1716484311481 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082F03AtU_exact : edge q11EdgeS000G032082F03U q11EdgeS000G032082Y = q11EdgeS000G032082F03 := by
  refine q11Edge082_exact q11EdgeS000G032082F03U q11EdgeS000G032082Y q11EdgeS000G032082F03LogArgument q11EdgeS000G032082F03AtanArgument q11EdgeS000G032082F03LogValue q11EdgeS000G032082F03AtanValue q11EdgeS000G032082F03
    q11EdgeS000G032082F03LogArgument_exact q11EdgeS000G032082F03AtanArgument_exact q11EdgeS000G032082F03LogValue_exact q11EdgeS000G032082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F03U = N3.frac (28173839139776271) (4771335707551250) := rfl
  have hBridge5 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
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
  have hInt17 : 0 < (4771335707551250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4771335707551249 rfl
  have hInt18 : (0 : Int) * 4771335707551250 ≤ (28173839139776271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28173839139776271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082F03LogValue.lo = N3.frac (3905056846429) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G032082F03LogValue.hi = N3.frac (3905056846431) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905056846429 : Int) * (2199023255552 : Int) = (3905056846429 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.lo) = N3.frac (3905056846429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905056846431 : Int) * (2199023255552 : Int) = (3905056846431 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.hi) = N3.frac (3905056846431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082F03AtanValue.lo = N3.frac (1716484311479) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082F03AtanValue.hi = N3.frac (1716484311481) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905056846429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706033590877 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706033590877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (28173839139776271 : Int) * (1706033590877 : Int) * (10492278180950855164887040000 : Int) = (48065515956423480336526679667 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.lo) - (1 : Rat))) = N3.frac (48065515956423480336526679667) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1716484311479 : Int) * (2098455636190171032977408 : Int) = (186925543821073602890625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.lo) = N3.frac (186925543821073602890625) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((48065515956423480336526679667 : Int) * 2098455636190171032977408 + (186925543821073602890625 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (49000143675528848350979804667 : Int) * 10492278180950855164887040000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.lo)) = N3.frac (49000143675528848350979804667) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905056846431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706033590879 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706033590879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (28173839139776271 : Int) * (1706033590879 : Int) * (10492278180950855164887040000 : Int) = (48065515956479828014806232209 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.hi) - (1 : Rat))) = N3.frac (48065515956479828014806232209) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1716484311481 : Int) * (2098455636190171032977408 : Int) = (186925543821291403359375 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.hi) = N3.frac (186925543821291403359375) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((48065515956479828014806232209 : Int) * 2098455636190171032977408 + (186925543821291403359375 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (49000143675586285031603107209 : Int) * 10492278180950855164887040000 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.hi)) = N3.frac (49000143675586285031603107209) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5134845531617 : Int) * 10492278180950855164887040000 ≤ (49000143675528848350979804667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552016337295293362147950592 rfl
  have hInt80 : (49000143675528848350979804667 : Int) * 1099511627776 < ((5134845531617 : Int)+1) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9940261843655561802739089407 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.lo))) = N3.frac (5134845531617) 1099511627776 := root129_rdn_cert (5134845531617 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5134845531624 : Int)-1) * 10492278180950855164887040000 < (49000143675586285031603107209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750645457767778604164317183 rfl
  have hInt84 : (49000143675586285031603107209 : Int) * 1099511627776 ≤ (5134845531624 : Int) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9741632723183076560722722816 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.hi))) = N3.frac (5134845531624) 1099511627776 := root129_rup_cert (5134845531624 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082F03.g.lo = N3.frac (5134845531617) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5134845531617 : Int) * 1099511627776 = (5134845531617 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.lo))) = q11EdgeS000G032082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082F03.g.hi = N3.frac (641855691453) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5134845531624 : Int) * 137438953472 = (641855691453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F03AtanValue.hi))) = q11EdgeS000G032082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082F03.l.lo = N3.frac (3905056846429) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905056846429 : Int) * 2199023255552 = (3905056846429 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.lo) = q11EdgeS000G032082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082F03.l.hi = N3.frac (3905056846431) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905056846431 : Int) * 2199023255552 = (3905056846431 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F03LogValue.hi) = q11EdgeS000G032082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082F03.a.lo = N3.frac (1716484311479) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716484311479 : Int) * 1099511627776 = (1716484311479 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082F03AtanValue.lo = q11EdgeS000G032082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082F03.a.hi = N3.frac (1716484311481) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716484311481 : Int) * 1099511627776 = (1716484311481 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082F03AtanValue.hi = q11EdgeS000G032082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082F03_exact : edge (q11EdgeS000G032082X + frequencyEdge 3) q11EdgeS000G032082Y = q11EdgeS000G032082F03 := by
  rw [q11EdgeS000G032082F03U_exact]
  exact q11EdgeS000G032082F03AtU_exact

end Li2Lean.P0.Q11Data
end
