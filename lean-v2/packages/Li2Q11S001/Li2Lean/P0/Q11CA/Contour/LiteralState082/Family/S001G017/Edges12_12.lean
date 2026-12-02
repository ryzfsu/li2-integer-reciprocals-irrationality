/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G017.Coordinates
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
def q11EdgeS001G017082F03U : Rat := ((7391154696602324487789 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082F03LogArgument : Rat := ((54645125434808824051613343802878281210108521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082F03AtanArgument : Rat := ((7391154696602324487789 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082F03U_exact : q11EdgeS001G017082X + frequencyEdge 3 = q11EdgeS001G017082F03U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 2 + (7 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (7391154696602324487789 : Int) * 1252434383128044805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G017082X + frequencyEdge 3) = N3.frac (7391154696602324487789) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082F03U = N3.frac (7391154696602324487789) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7391154696602324487789 : Int) * 1252434383128044805000 = (7391154696602324487789 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X + frequencyEdge 3) = q11EdgeS001G017082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082F03LogArgument_exact : q11EdgeS001G017082F03U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082F03LogArgument := by
  have hBridge1 : q11EdgeS001G017082F03U = N3.frac (7391154696602324487789) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7391154696602324487789 : Int) * (7391154696602324487789 : Int) * (1568591884041326121709456102087488025000000 : Int) = (54629167749106599349237718802878281210108521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082F03U * q11EdgeS001G017082F03U) = N3.frac (54629167749106599349237718802878281210108521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03U ^ 2) = (q11EdgeS001G017082F03U * q11EdgeS001G017082F03U) := pow_two q11EdgeS001G017082F03U
  have hBridge8 : (q11EdgeS001G017082F03U ^ 2) = N3.frac (54629167749106599349237718802878281210108521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54629167749106599349237718802878281210108521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (54645125434808824051613343802878281210108521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082F03U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (54645125434808824051613343802878281210108521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082F03LogArgument = N3.frac (54645125434808824051613343802878281210108521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54645125434808824051613343802878281210108521 : Int) * 1568591884041326121709456102087488025000000 = (54645125434808824051613343802878281210108521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082F03U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082F03AtanArgument_exact : q11EdgeS001G017082F03U / q11EdgeS001G017082Y = q11EdgeS001G017082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G017082F03U = N3.frac (7391154696602324487789) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7391154696602324487789 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (7391154696602324487789 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082F03U / q11EdgeS001G017082Y) = N3.frac (7391154696602324487789) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082F03AtanArgument = N3.frac (7391154696602324487789) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7391154696602324487789 : Int) * 126323733725000000000 = (7391154696602324487789 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082F03U / q11EdgeS001G017082Y) = q11EdgeS001G017082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082F03LogK : Int := 5
def q11EdgeS001G017082F03LogDown : Rat := ((1196992176313 : Rat) / 1099511627776)
def q11EdgeS001G017082F03LogUp : Rat := ((598496088157 : Rat) / 549755813888)
def q11EdgeS001G017082F03LogY : Rat := ((97480548537 : Rat) / 2296503804089)
theorem q11EdgeS001G017082F03LogK_exact : logRed q11EdgeS001G017082F03LogArgument = q11EdgeS001G017082F03LogK := by
  have hBridge1 : q11EdgeS001G017082F03LogArgument = N3.frac (54645125434808824051613343802878281210108521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (676942195552886394386421673102312829233881 : Int) * 54645125434808824051613343802878281210108521 + (-23582674094167237621295209478510057895121652 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082F03LogArgument.num = (54645125434808824051613343802878281210108521 : Int) ∧ q11EdgeS001G017082F03LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (676942195552886394386421673102312829233881) (-23582674094167237621295209478510057895121652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54645125434808824051613343802878281210108521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54645125434808824051613343802878281210108521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54645125434808824051613343802878281210108521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50194940289322435894702595266799616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54645125434808824051613343802878281210108521 : Int) * 1 * (50194940289322435894702595266799616800000000 : Int) = (54645125434808824051613343802878281210108521 : Int) * 1568591884041326121709456102087488025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082F03LogArgument / pow2z (5 : Int)) = N3.frac (54645125434808824051613343802878281210108521) (50194940289322435894702595266799616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50194940289322435894702595266799616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50194940289322435894702595266799616799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54645125434808824051613343802878281210108521 : Int) * 3 ≤ (4 : Int) * 50194940289322435894702595266799616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36844384852863271423970349658563623569674437 rfl
  have hBridge42 : (q11EdgeS001G017082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50194940289322435894702595266799616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50194940289322435894702595266799616799999999 rfl
  have hInt45 : (2 : Int) * 50194940289322435894702595266799616800000000 ≤ (54645125434808824051613343802878281210108521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63545495725781600365434840875035610030325563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G017082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54645125434808824051613343802878281210108521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G017082F03LogDown_exact : rdn (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK) = q11EdgeS001G017082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogArgument = N3.frac (54645125434808824051613343802878281210108521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50194940289322435894702595266799616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54645125434808824051613343802878281210108521 : Int) * 1 * (50194940289322435894702595266799616800000000 : Int) = (54645125434808824051613343802878281210108521 : Int) * 1568591884041326121709456102087488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK) = N3.frac (54645125434808824051613343802878281210108521) (50194940289322435894702595266799616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50194940289322435894702595266799616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196992176313 : Int) * 50194940289322435894702595266799616800000000 ≤ (54645125434808824051613343802878281210108521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33201486579278267369334859417058131917879296 rfl
  have hInt18 : (54645125434808824051613343802878281210108521 : Int) * 1099511627776 < ((1196992176313 : Int)+1) * 50194940289322435894702595266799616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16993453710044168525367735849741484882120703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK)) = N3.frac (1196992176313) 1099511627776 := root129_rdn_cert (1196992176313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F03LogDown = N3.frac (1196992176313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196992176313 : Int) * 1099511627776 = (1196992176313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK)) = q11EdgeS001G017082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F03LogUp_exact : rup (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK) = q11EdgeS001G017082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogArgument = N3.frac (54645125434808824051613343802878281210108521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50194940289322435894702595266799616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54645125434808824051613343802878281210108521 : Int) * 1 * (50194940289322435894702595266799616800000000 : Int) = (54645125434808824051613343802878281210108521 : Int) * 1568591884041326121709456102087488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK) = N3.frac (54645125434808824051613343802878281210108521) (50194940289322435894702595266799616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50194940289322435894702595266799616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196992176314 : Int)-1) * 50194940289322435894702595266799616800000000 < (54645125434808824051613343802878281210108521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33201486579278267369334859417058131917879295 rfl
  have hInt18 : (54645125434808824051613343802878281210108521 : Int) * 1099511627776 ≤ (1196992176314 : Int) * 50194940289322435894702595266799616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16993453710044168525367735849741484882120704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK)) = N3.frac (1196992176314) 1099511627776 := root129_rup_cert (1196992176314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F03LogUp = N3.frac (598496088157) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196992176314 : Int) * 549755813888 = (598496088157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082F03LogArgument / pow2z q11EdgeS001G017082F03LogK)) = q11EdgeS001G017082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F03LogY_exact : logCoordinate q11EdgeS001G017082F03LogDown = q11EdgeS001G017082F03LogY := by
  have hBridge1 : q11EdgeS001G017082F03LogDown = N3.frac (1196992176313) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196992176313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97480548537 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082F03LogDown - (1 : Rat)) = N3.frac (97480548537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196992176313 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296503804089 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082F03LogDown + (1 : Rat)) = N3.frac (2296503804089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97480548537 : Int) * 1099511627776 * (2296503804089 : Int) = (97480548537 : Int) * 1099511627776 * (2296503804089 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082F03LogDown - (1 : Rat)) / (q11EdgeS001G017082F03LogDown + (1 : Rat))) = N3.frac (97480548537) (2296503804089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082F03LogDown = ((q11EdgeS001G017082F03LogDown - (1 : Rat)) / (q11EdgeS001G017082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082F03LogDown = N3.frac (97480548537) (2296503804089) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt23 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97480548537 : Int) * 2296503804089 = (97480548537 : Int) * 2296503804089 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082F03LogDown = q11EdgeS001G017082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082F03LogH0 : Rat := ((1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532 : Rat) / 1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385)
def q11EdgeS001G017082F03LogH1 : Rat := ((298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489 : Rat) / 893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555)
def q11EdgeS001G017082F03LogH2 : Rat := ((11309752335412944580762121990734645480329994996779639623096558946941781387872 : Rat) / 56475975923560720976410587708872818080216925733068983278247090540953827779985)
def q11EdgeS001G017082F03LogH3 : Rat := ((306387078104800702946628625792447968631112724412375 : Rat) / 2141703773028392397977157541093318479344447902560557)
def q11EdgeS001G017082F03LogH4 : Rat := ((58098749060235398739882452 : Rat) / 522119042497329561218872179)
def q11EdgeS001G017082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F03LogP1 : Rat := ((9502457343074412840369 : Rat) / 5273929722195248093119921)
def q11EdgeS001G017082F03LogP2 : Rat := ((90296695556948829331761319029945782276056161 : Rat) / 27814334714654446726976071962250889342135687046241)
def q11EdgeS001G017082F03LogP3 : Rat := ((858040497750483111551176553925239715655573357602073219599371963409 : Rat) / 146690846554703171367300227815254072935628378527451904618823611794685266961)
def q11EdgeS001G017082F03LogP4 : Rat := ((8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921 : Rat) / 773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081)
def q11EdgeS001G017082F03LogP5 : Rat := ((77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849 : Rat) / 4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601)
def q11EdgeS001G017082F03LogP6 : Rat := ((736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281 : Rat) / 21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521)
theorem q11EdgeS001G017082F03LogH6_exact : hsum (q11EdgeS001G017082F03LogY ^ 2) 6 0 = q11EdgeS001G017082F03LogH6 := by
  have hBridge1 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt2 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge6 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge8 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082F03LogH5_exact : hsum (q11EdgeS001G017082F03LogY ^ 2) 5 1 = q11EdgeS001G017082F03LogH5 := by
  have hBridge1 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt2 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge6 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge8 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9502457343074412840369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5273929722195248093119921 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH6)) = q11EdgeS001G017082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 5 0 q11EdgeS001G017082F03LogH6 q11EdgeS001G017082F03LogH5 q11EdgeS001G017082F03LogH6_exact hBridge32
theorem q11EdgeS001G017082F03LogH4_exact : hsum (q11EdgeS001G017082F03LogY ^ 2) 4 2 = q11EdgeS001G017082F03LogH4 := by
  have hBridge1 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt2 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge6 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge8 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogH4 = N3.frac (58098749060235398739882452) (522119042497329561218872179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58013226944147729024319131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9502457343074412840369 : Int) * (1 : Int) * (58013226944147729024319131 : Int) = (9502457343074412840369 : Int) * 5273929722195248093119921 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH5) = N3.frac (9502457343074412840369) (58013226944147729024319131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58013226944147729024319131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522119042497329561218872179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58013226944147729024319131 + (9502457343074412840369 : Int) * 9) * (522119042497329561218872179 : Int) = (58098749060235398739882452 : Int) * 9 * 58013226944147729024319131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH5)) = N3.frac (58098749060235398739882452) (522119042497329561218872179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522119042497329561218872179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522119042497329561218872179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58098749060235398739882452 : Int) * 522119042497329561218872179 = (58098749060235398739882452 : Int) * 522119042497329561218872179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH5)) = q11EdgeS001G017082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 4 1 q11EdgeS001G017082F03LogH5 q11EdgeS001G017082F03LogH4 q11EdgeS001G017082F03LogH5_exact hBridge32
theorem q11EdgeS001G017082F03LogH3_exact : hsum (q11EdgeS001G017082F03LogY ^ 2) 3 3 = q11EdgeS001G017082F03LogH3 := by
  have hBridge1 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt2 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge6 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge8 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogH3 = N3.frac (306387078104800702946628625792447968631112724412375) (2141703773028392397977157541093318479344447902560557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F03LogH4 = N3.frac (58098749060235398739882452) (522119042497329561218872179) := rfl
  have hInt19 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522119042497329561218872179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305957681861198913996736791584759782763492557508651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9502457343074412840369 : Int) * (58098749060235398739882452 : Int) * (305957681861198913996736791584759782763492557508651 : Int) = (61342320514541278555976315384026552517166700532 : Int) * 5273929722195248093119921 * 522119042497329561218872179 := rfl
  have hBridge23 : ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH4) = N3.frac (61342320514541278555976315384026552517166700532) (305957681861198913996736791584759782763492557508651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305957681861198913996736791584759782763492557508651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2141703773028392397977157541093318479344447902560557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305957681861198913996736791584759782763492557508651 + (61342320514541278555976315384026552517166700532 : Int) * 7) * (2141703773028392397977157541093318479344447902560557 : Int) = (306387078104800702946628625792447968631112724412375 : Int) * 7 * 305957681861198913996736791584759782763492557508651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH4)) = N3.frac (306387078104800702946628625792447968631112724412375) (2141703773028392397977157541093318479344447902560557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2141703773028392397977157541093318479344447902560557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2141703773028392397977157541093318479344447902560557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306387078104800702946628625792447968631112724412375 : Int) * 2141703773028392397977157541093318479344447902560557 = (306387078104800702946628625792447968631112724412375 : Int) * 2141703773028392397977157541093318479344447902560557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH4)) = q11EdgeS001G017082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 3 2 q11EdgeS001G017082F03LogH4 q11EdgeS001G017082F03LogH3 q11EdgeS001G017082F03LogH4_exact hBridge32
theorem q11EdgeS001G017082F03LogH2_exact : hsum (q11EdgeS001G017082F03LogY ^ 2) 2 4 = q11EdgeS001G017082F03LogH2 := by
  have hBridge1 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt2 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge6 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge8 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogH2 = N3.frac (11309752335412944580762121990734645480329994996779639623096558946941781387872) (56475975923560720976410587708872818080216925733068983278247090540953827779985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F03LogH3 = N3.frac (306387078104800702946628625792447968631112724412375) (2141703773028392397977157541093318479344447902560557) := rfl
  have hInt19 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2141703773028392397977157541093318479344447902560557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11295195184712144195282117541774563616043385146613796655649418108190765555997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9502457343074412840369 : Int) * (306387078104800702946628625792447968631112724412375 : Int) * (11295195184712144195282117541774563616043385146613796655649418108190765555997 : Int) = (2911430140160077096000889792016372857321970033168593489428167750203166375 : Int) * 5273929722195248093119921 * 2141703773028392397977157541093318479344447902560557 := rfl
  have hBridge23 : ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH3) = N3.frac (2911430140160077096000889792016372857321970033168593489428167750203166375) (11295195184712144195282117541774563616043385146613796655649418108190765555997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11295195184712144195282117541774563616043385146613796655649418108190765555997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56475975923560720976410587708872818080216925733068983278247090540953827779985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11295195184712144195282117541774563616043385146613796655649418108190765555997 + (2911430140160077096000889792016372857321970033168593489428167750203166375 : Int) * 5) * (56475975923560720976410587708872818080216925733068983278247090540953827779985 : Int) = (11309752335412944580762121990734645480329994996779639623096558946941781387872 : Int) * 5 * 11295195184712144195282117541774563616043385146613796655649418108190765555997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH3)) = N3.frac (11309752335412944580762121990734645480329994996779639623096558946941781387872) (56475975923560720976410587708872818080216925733068983278247090540953827779985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56475975923560720976410587708872818080216925733068983278247090540953827779985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56475975923560720976410587708872818080216925733068983278247090540953827779985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11309752335412944580762121990734645480329994996779639623096558946941781387872 : Int) * 56475975923560720976410587708872818080216925733068983278247090540953827779985 = (11309752335412944580762121990734645480329994996779639623096558946941781387872 : Int) * 56475975923560720976410587708872818080216925733068983278247090540953827779985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH3)) = q11EdgeS001G017082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 2 3 q11EdgeS001G017082F03LogH3 q11EdgeS001G017082F03LogH2 q11EdgeS001G017082F03LogH3_exact hBridge32
theorem q11EdgeS001G017082F03LogH1_exact : hsum (q11EdgeS001G017082F03LogY ^ 2) 1 5 = q11EdgeS001G017082F03LogH1 := by
  have hBridge1 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt2 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge6 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge8 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogH1 = N3.frac (298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489) (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F03LogH2 = N3.frac (11309752335412944580762121990734645480329994996779639623096558946941781387872) (56475975923560720976410587708872818080216925733068983278247090540953827779985) := rfl
  have hInt19 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56475975923560720976410587708872818080216925733068983278247090540953827779985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297850328013250113035402459442390828846533815829433162180170366837323448913162410834024218799808581185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9502457343074412840369 : Int) * (11309752335412944580762121990734645480329994996779639623096558946941781387872 : Int) * (297850328013250113035402459442390828846533815829433162180170366837323448913162410834024218799808581185 : Int) = (107470439127997724963863091037902705321121764691467551136525580955742109509076995063248214408604768 : Int) * 5273929722195248093119921 * 56475975923560720976410587708872818080216925733068983278247090540953827779985 := rfl
  have hBridge23 : ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH2) = N3.frac (107470439127997724963863091037902705321121764691467551136525580955742109509076995063248214408604768) (297850328013250113035402459442390828846533815829433162180170366837323448913162410834024218799808581185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297850328013250113035402459442390828846533815829433162180170366837323448913162410834024218799808581185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297850328013250113035402459442390828846533815829433162180170366837323448913162410834024218799808581185 + (107470439127997724963863091037902705321121764691467551136525580955742109509076995063248214408604768 : Int) * 3) * (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 : Int) = (298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489 : Int) * 3 * 297850328013250113035402459442390828846533815829433162180170366837323448913162410834024218799808581185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH2)) = N3.frac (298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489) (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489 : Int) * 893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 = (298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489 : Int) * 893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH2)) = q11EdgeS001G017082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 1 4 q11EdgeS001G017082F03LogH2 q11EdgeS001G017082F03LogH1 q11EdgeS001G017082F03LogH2_exact hBridge32
theorem q11EdgeS001G017082F03LogH0_exact : hsum (q11EdgeS001G017082F03LogY ^ 2) 0 6 = q11EdgeS001G017082F03LogH0 := by
  have hBridge1 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt2 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge6 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge8 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F03LogH0 = N3.frac (1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532) (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F03LogH1 = N3.frac (298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489) (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555) := rfl
  have hInt19 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9502457343074412840369 : Int) * (298172739330634106210294048715504536962497181123507564833579943580190675241689641819213963443034395489 : Int) * (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) = (944457912118998949286149503020939802600237934329387004082485452115477897894318263899790592405976569678252148607833123565147 : Int) * 5273929722195248093119921 * 893550984039750339106207378327172486539601447488299486540511100511970346739487232502072656399425743555 := rfl
  have hBridge23 : ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH1) = N3.frac (944457912118998949286149503020939802600237934329387004082485452115477897894318263899790592405976569678252148607833123565147) (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 + (944457912118998949286149503020939802600237934329387004082485452115477897894318263899790592405976569678252148607833123565147 : Int) * 1) * (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) = (1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532 : Int) * 1 * 1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH1)) = N3.frac (1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532) (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532 : Int) * 1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 = (1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532 : Int) * 1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F03LogY ^ 2) * q11EdgeS001G017082F03LogH1)) = q11EdgeS001G017082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 0 5 q11EdgeS001G017082F03LogH1 q11EdgeS001G017082F03LogH0 q11EdgeS001G017082F03LogH1_exact hBridge32
theorem q11EdgeS001G017082F03LogP0_exact : (q11EdgeS001G017082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F03LogP0 := by
  have hBridge1 : q11EdgeS001G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082F03LogP1_exact : (q11EdgeS001G017082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F03LogP1 := by
  have hBridge1 : q11EdgeS001G017082F03LogP1 = N3.frac (9502457343074412840369) (5273929722195248093119921) := rfl
  have hBridge2 : q11EdgeS001G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt4 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge8 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge10 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9502457343074412840369 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 1 * 5273929722195248093119921 := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogP0 * (q11EdgeS001G017082F03LogY ^ 2)) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9502457343074412840369 : Int) * 5273929722195248093119921 = (9502457343074412840369 : Int) * 5273929722195248093119921 := rfl
  have hBridge19 : (q11EdgeS001G017082F03LogP0 * (q11EdgeS001G017082F03LogY ^ 2)) = q11EdgeS001G017082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 0 q11EdgeS001G017082F03LogP0 q11EdgeS001G017082F03LogP1 q11EdgeS001G017082F03LogP0_exact hBridge19
theorem q11EdgeS001G017082F03LogP2_exact : (q11EdgeS001G017082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F03LogP2 := by
  have hBridge1 : q11EdgeS001G017082F03LogP2 = N3.frac (90296695556948829331761319029945782276056161) (27814334714654446726976071962250889342135687046241) := rfl
  have hBridge2 : q11EdgeS001G017082F03LogP1 = N3.frac (9502457343074412840369) (5273929722195248093119921) := rfl
  have hBridge3 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt4 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge8 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge10 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge9.trans hBridge8
  have hInt11 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27814334714654446726976071962250889342135687046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9502457343074412840369 : Int) * (9502457343074412840369 : Int) * (27814334714654446726976071962250889342135687046241 : Int) = (90296695556948829331761319029945782276056161 : Int) * 5273929722195248093119921 * 5273929722195248093119921 := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogP1 * (q11EdgeS001G017082F03LogY ^ 2)) = N3.frac (90296695556948829331761319029945782276056161) (27814334714654446726976071962250889342135687046241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27814334714654446726976071962250889342135687046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27814334714654446726976071962250889342135687046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90296695556948829331761319029945782276056161 : Int) * 27814334714654446726976071962250889342135687046241 = (90296695556948829331761319029945782276056161 : Int) * 27814334714654446726976071962250889342135687046241 := rfl
  have hBridge19 : (q11EdgeS001G017082F03LogP1 * (q11EdgeS001G017082F03LogY ^ 2)) = q11EdgeS001G017082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 1 q11EdgeS001G017082F03LogP1 q11EdgeS001G017082F03LogP2 q11EdgeS001G017082F03LogP1_exact hBridge19
theorem q11EdgeS001G017082F03LogP3_exact : (q11EdgeS001G017082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F03LogP3 := by
  have hBridge1 : q11EdgeS001G017082F03LogP3 = N3.frac (858040497750483111551176553925239715655573357602073219599371963409) (146690846554703171367300227815254072935628378527451904618823611794685266961) := rfl
  have hBridge2 : q11EdgeS001G017082F03LogP2 = N3.frac (90296695556948829331761319029945782276056161) (27814334714654446726976071962250889342135687046241) := rfl
  have hBridge3 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt4 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge8 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge10 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge9.trans hBridge8
  have hInt11 : (27814334714654446726976071962250889342135687046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146690846554703171367300227815254072935628378527451904618823611794685266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90296695556948829331761319029945782276056161 : Int) * (9502457343074412840369 : Int) * (146690846554703171367300227815254072935628378527451904618823611794685266961 : Int) = (858040497750483111551176553925239715655573357602073219599371963409 : Int) * 27814334714654446726976071962250889342135687046241 * 5273929722195248093119921 := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogP2 * (q11EdgeS001G017082F03LogY ^ 2)) = N3.frac (858040497750483111551176553925239715655573357602073219599371963409) (146690846554703171367300227815254072935628378527451904618823611794685266961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146690846554703171367300227815254072935628378527451904618823611794685266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146690846554703171367300227815254072935628378527451904618823611794685266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (858040497750483111551176553925239715655573357602073219599371963409 : Int) * 146690846554703171367300227815254072935628378527451904618823611794685266961 = (858040497750483111551176553925239715655573357602073219599371963409 : Int) * 146690846554703171367300227815254072935628378527451904618823611794685266961 := rfl
  have hBridge19 : (q11EdgeS001G017082F03LogP2 * (q11EdgeS001G017082F03LogY ^ 2)) = q11EdgeS001G017082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 2 q11EdgeS001G017082F03LogP2 q11EdgeS001G017082F03LogP3 q11EdgeS001G017082F03LogP2_exact hBridge19
theorem q11EdgeS001G017082F03LogP4_exact : (q11EdgeS001G017082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F03LogP4 := by
  have hBridge1 : q11EdgeS001G017082F03LogP4 = N3.frac (8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921) (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081) := rfl
  have hBridge2 : q11EdgeS001G017082F03LogP3 = N3.frac (858040497750483111551176553925239715655573357602073219599371963409) (146690846554703171367300227815254072935628378527451904618823611794685266961) := rfl
  have hBridge3 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt4 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge8 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge10 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge9.trans hBridge8
  have hInt11 : (146690846554703171367300227815254072935628378527451904618823611794685266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (858040497750483111551176553925239715655573357602073219599371963409 : Int) * (9502457343074412840369 : Int) * (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 : Int) = (8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921 : Int) * 146690846554703171367300227815254072935628378527451904618823611794685266961 * 5273929722195248093119921 := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogP3 * (q11EdgeS001G017082F03LogY ^ 2)) = N3.frac (8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921) (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921 : Int) * 773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 = (8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921 : Int) * 773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 := rfl
  have hBridge19 : (q11EdgeS001G017082F03LogP3 * (q11EdgeS001G017082F03LogY ^ 2)) = q11EdgeS001G017082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 3 q11EdgeS001G017082F03LogP3 q11EdgeS001G017082F03LogP4 q11EdgeS001G017082F03LogP3_exact hBridge19
theorem q11EdgeS001G017082F03LogP5_exact : (q11EdgeS001G017082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F03LogP5 := by
  have hBridge1 : q11EdgeS001G017082F03LogP5 = N3.frac (77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849) (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601) := rfl
  have hBridge2 : q11EdgeS001G017082F03LogP4 = N3.frac (8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921) (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081) := rfl
  have hBridge3 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt4 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge8 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge10 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge9.trans hBridge8
  have hInt11 : (773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8153493228504302455746209768508817729947909494142122668050116058997677310332808026057921 : Int) * (9502457343074412840369 : Int) * (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 : Int) = (77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849 : Int) * 773637215618831462429616777772443711289698222933592629039403550226814153021201067101361607272230081 * 5273929722195248093119921 := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogP4 * (q11EdgeS001G017082F03LogY ^ 2)) = N3.frac (77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849) (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849 : Int) * 4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 = (77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849 : Int) * 4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 := rfl
  have hBridge19 : (q11EdgeS001G017082F03LogP4 * (q11EdgeS001G017082F03LogY ^ 2)) = q11EdgeS001G017082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 4 q11EdgeS001G017082F03LogP4 q11EdgeS001G017082F03LogP5 q11EdgeS001G017082F03LogP4_exact hBridge19
theorem q11EdgeS001G017082F03LogP6_exact : (q11EdgeS001G017082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F03LogP6 := by
  have hBridge1 : q11EdgeS001G017082F03LogP6 = N3.frac (736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281) (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521) := rfl
  have hBridge2 : q11EdgeS001G017082F03LogP5 = N3.frac (77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849) (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601) := rfl
  have hBridge3 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hInt4 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge8 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge10 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge9.trans hBridge8
  have hInt11 : (4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77478221600908210367760916658454082592472938677017759772492434151521129640306598948858995267670473067721012849 : Int) * (9502457343074412840369 : Int) * (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 : Int) = (736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281 : Int) * 4080108305648529063732464263825969551929622906526461569405875419744734329695017897913536844228266914099547722478178636543601 * 5273929722195248093119921 := rfl
  have hBridge15 : (q11EdgeS001G017082F03LogP5 * (q11EdgeS001G017082F03LogY ^ 2)) = N3.frac (736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281) (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281 : Int) * 21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 = (736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281 : Int) * 21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 := rfl
  have hBridge19 : (q11EdgeS001G017082F03LogP5 * (q11EdgeS001G017082F03LogY ^ 2)) = q11EdgeS001G017082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03LogY ^ 2) 5 q11EdgeS001G017082F03LogP5 q11EdgeS001G017082F03LogP6 q11EdgeS001G017082F03LogP5_exact hBridge19
def q11EdgeS001G017082F03LogPositive : QI := ⟨((1952007900587 : Rat) / 549755813888), ((3904015801175 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082F03LogPositive_exact : logPos q11EdgeS001G017082F03LogArgument q11EdgeS001G017082F03LogK = q11EdgeS001G017082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082F03LogArgument q11EdgeS001G017082F03LogK q11EdgeS001G017082F03LogDown q11EdgeS001G017082F03LogUp q11EdgeS001G017082F03LogY q11EdgeS001G017082F03LogH0 q11EdgeS001G017082F03LogP6 q11EdgeS001G017082F03LogPositive
    q11EdgeS001G017082F03LogDown_exact q11EdgeS001G017082F03LogUp_exact q11EdgeS001G017082F03LogY_exact q11EdgeS001G017082F03LogH0_exact q11EdgeS001G017082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F03LogDown = N3.frac (1196992176313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F03LogUp = N3.frac (598496088157) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082F03LogY = N3.frac (97480548537) (2296503804089) := rfl
  have hBridge7 : q11EdgeS001G017082F03LogH0 = N3.frac (1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532) (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385) := rfl
  have hBridge8 : q11EdgeS001G017082F03LogP6 = N3.frac (736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281) (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196992176313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196992176312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296503804089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296503804088 rfl
  have hInt15 : (0 : Int) * 2296503804089 ≤ (97480548537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97480548537 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G017082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97480548537 : Int) * (1571786155586802688486284891076019217295505056947017091225344522053838194830476208960611475620288738498004125302706608192851532 : Int) * (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 : Int) = (153218576629463953191629385383345649468319230575652648598560753486616241078316698574408641270402748555109191614196721337413905621560808684 : Int) * 2296503804089 * 1570841697674683689536998741572998277492904819012687704221262036601722716932581890696711685027882761928325873154098775069286385 := rfl
  have hBridge21 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0) = N3.frac (153218576629463953191629385383345649468319230575652648598560753486616241078316698574408641270402748555109191614196721337413905621560808684) (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (153218576629463953191629385383345649468319230575652648598560753486616241078316698574408641270402748555109191614196721337413905621560808684 : Int) * (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 : Int) = (306437153258927906383258770766691298936638461151305297197121506973232482156633397148817282540805497110218383228393442674827811243121617368 : Int) * 1 * 3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) = N3.frac (306437153258927906383258770766691298936638461151305297197121506973232482156633397148817282540805497110218383228393442674827811243121617368) (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49416638406296207001010046326740285665790274605702880567949788866619255569103266759080973383915627248259215811391033743368536116175224657995468787924345779505369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97480548537 : Int) * (736233495779896813614180843253055684034435609202486147158255988921994402229963775731395930388676284916192164161260437662759634901281 : Int) * (49416638406296207001010046326740285665790274605702880567949788866619255569103266759080973383915627248259215811391033743368536116175224657995468787924345779505369 : Int) = (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897 : Int) * 2296503804089 * 21518204462935471281200102633365146618943190984854530887725773441658824150937757998003957550637384019875322023904703309274822138134705866875838175521 := rfl
  have hBridge31 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) = N3.frac (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897) (49416638406296207001010046326740285665790274605702880567949788866619255569103266759080973383915627248259215811391033743368536116175224657995468787924345779505369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296503804089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97480548537 : Int) * (97480548537 : Int) * (5273929722195248093119921 : Int) = (9502457343074412840369 : Int) * 2296503804089 * 2296503804089 := rfl
  have hBridge36 : (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) = N3.frac (9502457343074412840369) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G017082F03LogY ^ 2) = (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogY) := pow_two q11EdgeS001G017082F03LogY
  have hBridge38 : (q11EdgeS001G017082F03LogY ^ 2) = N3.frac (9502457343074412840369) (5273929722195248093119921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5273929722195248093119921 - (9502457343074412840369 : Int) * 1) * (5273929722195248093119921 : Int) = (5264427264852173680279552 : Int) * 1 * 5273929722195248093119921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2)) = N3.frac (5264427264852173680279552) (5273929722195248093119921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49416638406296207001010046326740285665790274605702880567949788866619255569103266759080973383915627248259215811391033743368536116175224657995468787924345779505369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5273929722195248093119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49327600530702653923578650428285690392463659037886273871387379188799002530163217637274890241334891803531802902206460995133247214503534782921360277893872435068928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5264427264852173680279552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897 : Int) * 5273929722195248093119921 * (49327600530702653923578650428285690392463659037886273871387379188799002530163217637274890241334891803531802902206460995133247214503534782921360277893872435068928 : Int) = (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897 : Int) * 49416638406296207001010046326740285665790274605702880567949788866619255569103266759080973383915627248259215811391033743368536116175224657995468787924345779505369 * (5264427264852173680279552 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))) = N3.frac (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897) (49327600530702653923578650428285690392463659037886273871387379188799002530163217637274890241334891803531802902206460995133247214503534782921360277893872435068928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49327600530702653923578650428285690392463659037886273871387379188799002530163217637274890241334891803531802902206460995133247214503534782921360277893872435068928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897 : Int) * (24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 : Int) = (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897 : Int) * 1 * 49327600530702653923578650428285690392463659037886273871387379188799002530163217637274890241334891803531802902206460995133247214503534782921360277893872435068928 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2)))) = N3.frac (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897) (24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G017082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G017082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G017082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G017082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598496088157 : Int) * 1099511627776 - (1196992176313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G017082F03LogUp - q11EdgeS001G017082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196992176313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196992176313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196992176313 : Int) = (1 : Int) * 1099511627776 * (1196992176313 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G017082F03LogUp - q11EdgeS001G017082F03LogDown) / q11EdgeS001G017082F03LogDown) = N3.frac (1) (1196992176313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((306437153258927906383258770766691298936638461151305297197121506973232482156633397148817282540805497110218383228393442674827811243121617368 : Int) * 24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 - (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897 : Int) * 3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265) * (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) = (806608052289992071589907073272321230955709850803403724293888128147508637145933079740910927569824303893717892831734832274686527246822343307188634867230940578509223 : Int) * 3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 * 24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) = N3.frac (806608052289992071589907073272321230955709850803403724293888128147508637145933079740910927569824303893717892831734832274686527246822343307188634867230940578509223) (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G017082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((806608052289992071589907073272321230955709850803403724293888128147508637145933079740910927569824303893717892831734832274686527246822343307188634867230940578509223 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640) * (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 : Int) = (643076362852995984161598101330698131251350150183525918161727161350107405751697280654255899236947280698917861857562579528444838022709181173030181314461900286653577814480051055563 : Int) * 9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) + ((q11EdgeS001G017082F03LogK : Rat) * L2.lo)) = N3.frac (643076362852995984161598101330698131251350150183525918161727161350107405751697280654255899236947280698917861857562579528444838022709181173030181314461900286653577814480051055563) (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((306437153258927906383258770766691298936638461151305297197121506973232482156633397148817282540805497110218383228393442674827811243121617368 : Int) * 24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 + (71768445019937416008368798082225083581082536382264114729130497548381409633420284875936123667017631866953711235740819988682503427358721723975897 : Int) * 3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265) * (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) = (806608052289992126851609738624131557399684374116718081727441142490876978576416191994596345303443658364533116435311369829044178767253734592716273933446668039949913 : Int) * 3607443934331533958611519457134396375947900346569437365900284330412335773646442845333510383229789948801908308861630317849071337699075028265 * 24663800265351326961789325214142845196231829518943136935693689594399501265081608818637445120667445901765901451103230497566623607251767391460680138946936217534464 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) = N3.frac (806608052289992126851609738624131557399684374116718081727441142490876978576416191994596345303443658364533116435311369829044178767253734592716273933446668039949913) (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196992176313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((806608052289992126851609738624131557399684374116718081727441142490876978576416191994596345303443658364533116435311369829044178767253734592716273933446668039949913 : Int) * 1196992176313 + (1 : Int) * 9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640) * (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) = (806608052297924979956304783730691502941961446148153424057493135722063977256081979050100898615413252378663484273034869640347279799908503979923185491001074758127193 : Int) * 9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 * 1196992176313 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) + ((q11EdgeS001G017082F03LogUp - q11EdgeS001G017082F03LogDown) / q11EdgeS001G017082F03LogDown)) = N3.frac (806608052297924979956304783730691502941961446148153424057493135722063977256081979050100898615413252378663484273034869640347279799908503979923185491001074758127193) (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G017082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((806608052297924979956304783730691502941961446148153424057493135722063977256081979050100898615413252378663484273034869640347279799908503979923185491001074758127193 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640) * (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 : Int) = (643076362853147292381772423954316668703813224798660628030470128562756195705145752711186613099955227580418538457038151556157852870397090859701444075916096957341821285005274829877 : Int) * 9495563102160260880288890207444995400549254364793107720242070493843807987056419395175416371456966672179872058674743741563150088791930445712361853494570443750768640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) + ((q11EdgeS001G017082F03LogUp - q11EdgeS001G017082F03LogDown) / q11EdgeS001G017082F03LogDown)) + ((q11EdgeS001G017082F03LogK : Rat) * L2.hi)) = N3.frac (643076362853147292381772423954316668703813224798660628030470128562756195705145752711186613099955227580418538457038151556157852870397090859701444075916096957341821285005274829877) (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904015801174 : Int) * 181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 ≤ (643076362852995984161598101330698131251350150183525918161727161350107405751697280654255899236947280698917861857562579528444838022709181173030181314461900286653577814480051055563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5276952601970102833422096186549879672903291831314688300809988994682388617709987583246848226852975052667052026511775560149873192540462707127060152844089186041479181661150117888 rfl
  have hInt114 : (643076362852995984161598101330698131251350150183525918161727161350107405751697280654255899236947280698917861857562579528444838022709181173030181314461900286653577814480051055563 : Int) * 1099511627776 < ((3904015801174 : Int)+1) * 181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175836540404931845719451328485481435187426419411229633145457529885089950002598304713647537520235775255939516475432647000792778342339802446993611186087384426758520818338849882111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) + ((q11EdgeS001G017082F03LogK : Rat) * L2.lo))) = N3.frac (3904015801174) 1099511627776 := root129_rdn_cert (3904015801174 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904015801175 : Int)-1) * 181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 < (643076362853147292381772423954316668703813224798660628030470128562756195705145752711186613099955227580418538457038151556157852870397090859701444075916096957341821285005274829877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171642100061728973206423193832645270293412865130385871232478567307527164473650129548803595529404884587405640165981713321940162819338712555043630407714493689433748944301747863551 rfl
  have hInt118 : (643076362853147292381772423954316668703813224798660628030470128562756195705145752711186613099955227580418538457038151556157852870397090859701444075916096957341821285005274829877 : Int) * 1099511627776 ≤ (3904015801175 : Int) * 181113493006901948552873424672031314860329711242544321446267518879772338620308292296894385747088750308606568501944422560942651534880265154120671338931473612800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9471392945172975346450230839386044566916846112158450213788951572245174146658162748090790217683865721200928335962709239002488715541552599077040931216979923366251055698252136448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) + ((q11EdgeS001G017082F03LogUp - q11EdgeS001G017082F03LogDown) / q11EdgeS001G017082F03LogDown)) + ((q11EdgeS001G017082F03LogK : Rat) * L2.hi))) = N3.frac (3904015801175) 1099511627776 := root129_rup_cert (3904015801175 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G017082F03LogPositive.lo = N3.frac (1952007900587) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G017082F03LogPositive.hi = N3.frac (3904015801175) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904015801174 : Int) * 549755813888 = (1952007900587 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) + ((q11EdgeS001G017082F03LogK : Rat) * L2.lo))) = q11EdgeS001G017082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904015801175 : Int) * 1099511627776 = (3904015801175 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G017082F03LogY * q11EdgeS001G017082F03LogP6) / ((1 : Rat) - (q11EdgeS001G017082F03LogY ^ 2))))) + ((q11EdgeS001G017082F03LogUp - q11EdgeS001G017082F03LogDown) / q11EdgeS001G017082F03LogDown)) + ((q11EdgeS001G017082F03LogK : Rat) * L2.hi))) = q11EdgeS001G017082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G017082F03LogValue : QI := ⟨((1952007900587 : Rat) / 549755813888), ((3904015801175 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082F03LogValue_exact : logI q11EdgeS001G017082F03LogArgument = q11EdgeS001G017082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082F03LogArgument q11EdgeS001G017082F03LogK q11EdgeS001G017082F03LogPositive q11EdgeS001G017082F03LogValue q11EdgeS001G017082F03LogK_exact q11EdgeS001G017082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F03LogArgument = N3.frac (54645125434808824051613343802878281210108521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (54645125434808824051613343802878281210108521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54645125434808824051613343802878281210108520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F03LogPositive.lo = N3.frac (1952007900587) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G017082F03LogPositive.hi = N3.frac (3904015801175) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082F03LogValue.lo = N3.frac (1952007900587) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G017082F03LogValue.hi = N3.frac (3904015801175) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952007900587 : Int) * 549755813888 = (1952007900587 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G017082F03LogPositive.lo = q11EdgeS001G017082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904015801175 : Int) * 1099511627776 = (3904015801175 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082F03LogPositive.hi = q11EdgeS001G017082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082F03AtanMagnitude : Rat := ((7391154696602324487789 : Rat) / 126323733725000000000)
def q11EdgeS001G017082F03AtanReduced : Rat := ((126323733725000000000 : Rat) / 7391154696602324487789)
def q11EdgeS001G017082F03AtanRatio : Rat := ((126323733725000000000 : Rat) / 7391154696602324487789)
def q11EdgeS001G017082F03AtanDown : Rat := ((1174498605 : Rat) / 68719476736)
def q11EdgeS001G017082F03AtanUp : Rat := ((18791977681 : Rat) / 1099511627776)
def q11EdgeS001G017082F03AtanIndex : Nat := 0
theorem q11EdgeS001G017082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082F03AtanArgument = q11EdgeS001G017082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082F03AtanArgument = N3.frac (7391154696602324487789) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (7391154696602324487789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7391154696602324487789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082F03AtanMagnitude = N3.frac (7391154696602324487789) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7391154696602324487789 : Int) * 126323733725000000000 = (7391154696602324487789 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082F03AtanArgument = q11EdgeS001G017082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082F03AtanMagnitude = q11EdgeS001G017082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G017082F03AtanMagnitude = N3.frac (7391154696602324487789) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (7391154696602324487789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7264830962877324487788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (7391154696602324487789 : Int) = (126323733725000000000 : Int) * 1 * (7391154696602324487789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082F03AtanMagnitude) = N3.frac (126323733725000000000) (7391154696602324487789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082F03AtanReduced = N3.frac (126323733725000000000) (7391154696602324487789) := rfl
  have hInt14 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 7391154696602324487789 = (126323733725000000000 : Int) * 7391154696602324487789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082F03AtanMagnitude) = q11EdgeS001G017082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082F03AtanIndex_exact : atIdx q11EdgeS001G017082F03AtanReduced = q11EdgeS001G017082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G017082F03AtanReduced = N3.frac (126323733725000000000) (7391154696602324487789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7391154696602324487789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7391154696602324487788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 7391154696602324487789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6380564826802324487788 rfl
  have hBridge13 : q11EdgeS001G017082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082F03AtanIndex]
theorem q11EdgeS001G017082F03AtanRatio_exact : (q11EdgeS001G017082F03AtanReduced - (q11EdgeS001G017082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082F03AtanReduced * ((q11EdgeS001G017082F03AtanIndex : Rat) / 4)) = q11EdgeS001G017082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G017082F03AtanReduced = N3.frac (126323733725000000000) (7391154696602324487789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 7391154696602324487789) * (7391154696602324487789 : Int) = (126323733725000000000 : Int) * 7391154696602324487789 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082F03AtanReduced - ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (7391154696602324487789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7391154696602324487789 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082F03AtanReduced * ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082F03AtanReduced * ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (7391154696602324487789 : Int) = (126323733725000000000 : Int) * 7391154696602324487789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F03AtanReduced - ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F03AtanReduced * ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (7391154696602324487789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082F03AtanRatio = N3.frac (126323733725000000000) (7391154696602324487789) := rfl
  have hInt35 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7391154696602324487789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 7391154696602324487789 = (126323733725000000000 : Int) * 7391154696602324487789 := rfl
  have hBridge38 : ((q11EdgeS001G017082F03AtanReduced - ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F03AtanReduced * ((q11EdgeS001G017082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082F03AtanDown_exact : rdn q11EdgeS001G017082F03AtanRatio = q11EdgeS001G017082F03AtanDown := by
  have hBridge1 : q11EdgeS001G017082F03AtanRatio = N3.frac (126323733725000000000) (7391154696602324487789) := rfl
  have hInt2 : 0 < (7391154696602324487789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18791977680 : Int) * 7391154696602324487789 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6738684334951679450480 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((18791977680 : Int)+1) * 7391154696602324487789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652470361650645037308 rfl
  have hBridge5 : (rdn q11EdgeS001G017082F03AtanRatio) = N3.frac (18791977680) 1099511627776 := root129_rdn_cert (18791977680 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18791977680 : Int) * 68719476736 = (1174498605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082F03AtanRatio) = q11EdgeS001G017082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082F03AtanUp_exact : rup q11EdgeS001G017082F03AtanRatio = q11EdgeS001G017082F03AtanUp := by
  have hBridge1 : q11EdgeS001G017082F03AtanRatio = N3.frac (126323733725000000000) (7391154696602324487789) := rfl
  have hInt2 : 0 < (7391154696602324487789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18791977681 : Int)-1) * 7391154696602324487789 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6738684334951679450479 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (18791977681 : Int) * 7391154696602324487789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652470361650645037309 rfl
  have hBridge5 : (rup q11EdgeS001G017082F03AtanRatio) = N3.frac (18791977681) 1099511627776 := root129_rup_cert (18791977681 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F03AtanUp = N3.frac (18791977681) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18791977681 : Int) * 1099511627776 = (18791977681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082F03AtanRatio) = q11EdgeS001G017082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082F03AtanH0 : Rat := ((25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311 : Rat) / (11 * 2 ^ 360))
def q11EdgeS001G017082F03AtanH1 : Rat := ((5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451 : Rat) / (33 * 2 ^ 288))
def q11EdgeS001G017082F03AtanH2 : Rat := ((1158193556362941687190371118236081725001031357762941733685265188771 : Rat) / (55 * 2 ^ 216))
def q11EdgeS001G017082F03AtanH3 : Rat := ((245252477440663610587917181991018343129733751 : Rat) / (77 * 2 ^ 144))
def q11EdgeS001G017082F03AtanH4 : Rat := ((51933616288807774836431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G017082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F03AtanP1 : Rat := ((1379446973146946025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G017082F03AtanP2 : Rat := ((1902873951724271227782857784263300625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G017082F03AtanP3 : Rat := ((2624913712986213839077980224736057596683057705223765625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G017082F03AtanP4 : Rat := ((3620929276150744107138143935418513234751669129858878293695957219125390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G017082F03AtanP5 : Rat := ((4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G017082F03AtanP6 : Rat := ((6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G017082F03AtanH6_exact : hsum (-q11EdgeS001G017082F03AtanDown ^ 2) 6 0 = q11EdgeS001G017082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge8 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (-1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082F03AtanH5_exact : hsum (-q11EdgeS001G017082F03AtanDown ^ 2) 5 1 = q11EdgeS001G017082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge8 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (-1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1379446973146946025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH6)) = q11EdgeS001G017082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F03AtanDown ^ 2) 5 0 q11EdgeS001G017082F03AtanH6 q11EdgeS001G017082F03AtanH5 q11EdgeS001G017082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d4ba1ed8eef280f : q11EdgeS001G017082F03AtanH4 = N3.frac (51933616288807774836431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanH4_exact : hsum (-q11EdgeS001G017082F03AtanDown ^ 2) 4 2 = q11EdgeS001G017082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge8 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (-1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F03AtanH4 = N3.frac (51933616288807774836431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7d4ba1ed8eef280f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1379446973146946025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-1379446973146946025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH5) = N3.frac (-1379446973146946025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-1379446973146946025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51933616288807774836431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH5)) = N3.frac (51933616288807774836431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51933616288807774836431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51933616288807774836431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH5)) = q11EdgeS001G017082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F03AtanDown ^ 2) 4 1 q11EdgeS001G017082F03AtanH5 q11EdgeS001G017082F03AtanH4 q11EdgeS001G017082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_db8199b49293f4e6 : q11EdgeS001G017082F03AtanH3 = N3.frac (245252477440663610587917181991018343129733751) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanH3_exact : hsum (-q11EdgeS001G017082F03AtanDown ^ 2) 3 3 = q11EdgeS001G017082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge8 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (-1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F03AtanH3 = N3.frac (245252477440663610587917181991018343129733751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_db8199b49293f4e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F03AtanH4 = N3.frac (51933616288807774836431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7d4ba1ed8eef280f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1379446973146946025 : Int) * (51933616288807774836431 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-7959963310463424139388429730519062292975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH4) = N3.frac (-7959963310463424139388429730519062292975) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-7959963310463424139388429730519062292975 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245252477440663610587917181991018343129733751 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH4)) = N3.frac (245252477440663610587917181991018343129733751) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245252477440663610587917181991018343129733751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245252477440663610587917181991018343129733751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH4)) = q11EdgeS001G017082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F03AtanDown ^ 2) 3 2 q11EdgeS001G017082F03AtanH4 q11EdgeS001G017082F03AtanH3 q11EdgeS001G017082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bbfc160976bf1417 : q11EdgeS001G017082F03AtanH2 = N3.frac (1158193556362941687190371118236081725001031357762941733685265188771) (((55 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanH2_exact : hsum (-q11EdgeS001G017082F03AtanDown ^ 2) 2 4 = q11EdgeS001G017082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge8 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (-1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F03AtanH2 = N3.frac (1158193556362941687190371118236081725001031357762941733685265188771) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bbfc160976bf1417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F03AtanH3 = N3.frac (245252477440663610587917181991018343129733751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_db8199b49293f4e6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1379446973146946025 : Int) * (245252477440663610587917181991018343129733751 : Int) * (((11 * 2 ^ 216 : Nat) : Int) : Int) = (-48330398237473297345437256858606101362938328619698022431112825 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH3) = N3.frac (-48330398237473297345437256858606101362938328619698022431112825) (((11 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 216 : Nat) : Int) + (-48330398237473297345437256858606101362938328619698022431112825 : Int) * 5) * (((55 * 2 ^ 216 : Nat) : Int) : Int) = (1158193556362941687190371118236081725001031357762941733685265188771 : Int) * 5 * ((11 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH3)) = N3.frac (1158193556362941687190371118236081725001031357762941733685265188771) (((55 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (1158193556362941687190371118236081725001031357762941733685265188771 : Int) * ((55 * 2 ^ 216 : Nat) : Int) = (1158193556362941687190371118236081725001031357762941733685265188771 : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH3)) = q11EdgeS001G017082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F03AtanDown ^ 2) 2 3 q11EdgeS001G017082F03AtanH3 q11EdgeS001G017082F03AtanH2 q11EdgeS001G017082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_640410cc392f4284 : q11EdgeS001G017082F03AtanH1 = N3.frac (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451) (((33 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanH1_exact : hsum (-q11EdgeS001G017082F03AtanDown ^ 2) 1 5 = q11EdgeS001G017082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge8 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (-1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F03AtanH1 = N3.frac (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451) (((33 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_640410cc392f4284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F03AtanH2 = N3.frac (1158193556362941687190371118236081725001031357762941733685265188771) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bbfc160976bf1417
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1379446973146946025 : Int) * (1158193556362941687190371118236081725001031357762941733685265188771 : Int) * (((11 * 2 ^ 288 : Nat) : Int) : Int) = (-319533319128631347811683610407361297806577669881642941006225675884817572148754617055 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH2) = N3.frac (-319533319128631347811683610407361297806577669881642941006225675884817572148754617055) (((11 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 288 : Nat) : Int) + (-319533319128631347811683610407361297806577669881642941006225675884817572148754617055 : Int) * 3) * (((33 * 2 ^ 288 : Nat) : Int) : Int) = (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451 : Int) * 3 * ((11 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH2)) = N3.frac (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451) (((33 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451 : Int) * ((33 * 2 ^ 288 : Nat) : Int) = (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451 : Int) * ((33 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH2)) = q11EdgeS001G017082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F03AtanDown ^ 2) 1 4 q11EdgeS001G017082F03AtanH2 q11EdgeS001G017082F03AtanH1 q11EdgeS001G017082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d76d9d7b6c4a2a4 : q11EdgeS001G017082F03AtanH0 = N3.frac (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311) (((11 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanH0_exact : hsum (-q11EdgeS001G017082F03AtanDown ^ 2) 0 6 = q11EdgeS001G017082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge8 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (-1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F03AtanH0 = N3.frac (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311) (((11 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0d76d9d7b6c4a2a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F03AtanH1 = N3.frac (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451) (((33 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_640410cc392f4284
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1379446973146946025 : Int) * (5469597000550267169665769678783807157211597925761179963022085068797100014421420867012451 : Int) * (((11 * 2 ^ 360 : Nat) : Int) : Int) = (-2515006342247560306373169326127963512431360391767710939995972558392132918047823580002010518840118766652425 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((33 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH1) = N3.frac (-2515006342247560306373169326127963512431360391767710939995972558392132918047823580002010518840118766652425) (((11 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 360 : Nat) : Int) + (-2515006342247560306373169326127963512431360391767710939995972558392132918047823580002010518840118766652425 : Int) * 1) * (((11 * 2 ^ 360 : Nat) : Int) : Int) = (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311 : Int) * 1 * ((11 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH1)) = N3.frac (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311) (((11 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311 : Int) * ((11 * 2 ^ 360 : Nat) : Int) = (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311 : Int) * ((11 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F03AtanDown ^ 2)) * q11EdgeS001G017082F03AtanH1)) = q11EdgeS001G017082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F03AtanDown ^ 2) 0 5 q11EdgeS001G017082F03AtanH1 q11EdgeS001G017082F03AtanH0 q11EdgeS001G017082F03AtanH1_exact hBridge33
theorem q11EdgeS001G017082F03AtanP0_exact : (q11EdgeS001G017082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2ffefc6e9b53bfed : q11EdgeS001G017082F03AtanP1 = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanP1_exact : (q11EdgeS001G017082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G017082F03AtanP1 = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2ffefc6e9b53bfed
  have hBridge2 : q11EdgeS001G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge10 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1379446973146946025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03AtanP0 * (q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1379446973146946025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (1379446973146946025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F03AtanP0 * (q11EdgeS001G017082F03AtanDown ^ 2)) = q11EdgeS001G017082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03AtanDown ^ 2) 0 q11EdgeS001G017082F03AtanP0 q11EdgeS001G017082F03AtanP1 q11EdgeS001G017082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_603866492302ce75 : q11EdgeS001G017082F03AtanP2 = N3.frac (1902873951724271227782857784263300625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanP2_exact : (q11EdgeS001G017082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G017082F03AtanP2 = N3.frac (1902873951724271227782857784263300625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_603866492302ce75
  have hBridge2 : q11EdgeS001G017082F03AtanP1 = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2ffefc6e9b53bfed
  have hBridge3 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge10 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1379446973146946025 : Int) * (1379446973146946025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1902873951724271227782857784263300625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03AtanP1 * (q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (1902873951724271227782857784263300625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1902873951724271227782857784263300625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1902873951724271227782857784263300625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F03AtanP1 * (q11EdgeS001G017082F03AtanDown ^ 2)) = q11EdgeS001G017082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03AtanDown ^ 2) 1 q11EdgeS001G017082F03AtanP1 q11EdgeS001G017082F03AtanP2 q11EdgeS001G017082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dd7a1d5dbf270b3c : q11EdgeS001G017082F03AtanP3 = N3.frac (2624913712986213839077980224736057596683057705223765625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanP3_exact : (q11EdgeS001G017082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G017082F03AtanP3 = N3.frac (2624913712986213839077980224736057596683057705223765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_dd7a1d5dbf270b3c
  have hBridge2 : q11EdgeS001G017082F03AtanP2 = N3.frac (1902873951724271227782857784263300625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_603866492302ce75
  have hBridge3 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge10 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1902873951724271227782857784263300625 : Int) * (1379446973146946025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (2624913712986213839077980224736057596683057705223765625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03AtanP2 * (q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (2624913712986213839077980224736057596683057705223765625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2624913712986213839077980224736057596683057705223765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (2624913712986213839077980224736057596683057705223765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F03AtanP2 * (q11EdgeS001G017082F03AtanDown ^ 2)) = q11EdgeS001G017082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03AtanDown ^ 2) 2 q11EdgeS001G017082F03AtanP2 q11EdgeS001G017082F03AtanP3 q11EdgeS001G017082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dcfdafa363f6f864 : q11EdgeS001G017082F03AtanP4 = N3.frac (3620929276150744107138143935418513234751669129858878293695957219125390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanP4_exact : (q11EdgeS001G017082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G017082F03AtanP4 = N3.frac (3620929276150744107138143935418513234751669129858878293695957219125390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dcfdafa363f6f864
  have hBridge2 : q11EdgeS001G017082F03AtanP3 = N3.frac (2624913712986213839077980224736057596683057705223765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_dd7a1d5dbf270b3c
  have hBridge3 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge10 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2624913712986213839077980224736057596683057705223765625 : Int) * (1379446973146946025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (3620929276150744107138143935418513234751669129858878293695957219125390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03AtanP3 * (q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (3620929276150744107138143935418513234751669129858878293695957219125390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3620929276150744107138143935418513234751669129858878293695957219125390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (3620929276150744107138143935418513234751669129858878293695957219125390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F03AtanP3 * (q11EdgeS001G017082F03AtanDown ^ 2)) = q11EdgeS001G017082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03AtanDown ^ 2) 3 q11EdgeS001G017082F03AtanP3 q11EdgeS001G017082F03AtanP4 q11EdgeS001G017082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3af7673162f62e32 : q11EdgeS001G017082F03AtanP5 = N3.frac (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanP5_exact : (q11EdgeS001G017082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G017082F03AtanP5 = N3.frac (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3af7673162f62e32
  have hBridge2 : q11EdgeS001G017082F03AtanP4 = N3.frac (3620929276150744107138143935418513234751669129858878293695957219125390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dcfdafa363f6f864
  have hBridge3 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge10 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3620929276150744107138143935418513234751669129858878293695957219125390625 : Int) * (1379446973146946025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03AtanP4 * (q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F03AtanP4 * (q11EdgeS001G017082F03AtanDown ^ 2)) = q11EdgeS001G017082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03AtanDown ^ 2) 4 q11EdgeS001G017082F03AtanP4 q11EdgeS001G017082F03AtanP5 q11EdgeS001G017082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be62e80a6891798a : q11EdgeS001G017082F03AtanP6 = N3.frac (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanP6_exact : (q11EdgeS001G017082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G017082F03AtanP6 = N3.frac (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_be62e80a6891798a
  have hBridge2 : q11EdgeS001G017082F03AtanP5 = N3.frac (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3af7673162f62e32
  have hBridge3 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174498605 : Int) * (1174498605 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1379446973146946025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F03AtanDown ^ 2) = (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanDown) := pow_two q11EdgeS001G017082F03AtanDown
  have hBridge10 : (q11EdgeS001G017082F03AtanDown ^ 2) = N3.frac (1379446973146946025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4994879929965306214225779491887499947026235619138023220162264144477421277019358253916015625 : Int) * (1379446973146946025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F03AtanP5 * (q11EdgeS001G017082F03AtanDown ^ 2)) = N3.frac (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F03AtanP5 * (q11EdgeS001G017082F03AtanDown ^ 2)) = q11EdgeS001G017082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F03AtanDown ^ 2) 5 q11EdgeS001G017082F03AtanP5 q11EdgeS001G017082F03AtanP6 q11EdgeS001G017082F03AtanP5_exact hBridge19
def q11EdgeS001G017082F03AtanSeries : QI := ⟨((1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Rat) / (143 * 2 ^ 468)), ((1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Rat) / (143 * 2 ^ 468))⟩
def q11EdgeS001G017082F03AtanShifted : QI := ⟨((1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Rat) / (143 * 2 ^ 468)), ((1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Rat) / (143 * 2 ^ 468))⟩
def q11EdgeS001G017082F03AtanPositive : QI := ⟨((16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409 : Rat) / (13637542724609375 * 2 ^ 468)), ((16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063 : Rat) / (13637542724609375 * 2 ^ 468))⟩
def q11EdgeS001G017082F03AtanValue : QI := ⟨((1708318677947 : Rat) / 1099511627776), ((1708318677949 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3187848effa2f895 : q11EdgeS001G017082F03AtanSeries.lo = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc3e76521f8faf7b : q11EdgeS001G017082F03AtanSeries.hi = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanSeries_exact : atser q11EdgeS001G017082F03AtanRatio = q11EdgeS001G017082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082F03AtanRatio q11EdgeS001G017082F03AtanDown q11EdgeS001G017082F03AtanUp q11EdgeS001G017082F03AtanH0 q11EdgeS001G017082F03AtanP6 q11EdgeS001G017082F03AtanSeries
    q11EdgeS001G017082F03AtanDown_exact q11EdgeS001G017082F03AtanUp_exact q11EdgeS001G017082F03AtanH0_exact q11EdgeS001G017082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F03AtanDown = N3.frac (1174498605) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G017082F03AtanUp = N3.frac (18791977681) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G017082F03AtanH0 = N3.frac (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311) (((11 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0d76d9d7b6c4a2a4
  have hBridge7 : q11EdgeS001G017082F03AtanP6 = N3.frac (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_be62e80a6891798a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1174498605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174498605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (1174498605 : Int) * (25831453404169917946477913395356579337620076677599750866840204714295907143342645054520686971713615614584632311 : Int) * (((11 * 2 ^ 396 : Nat) : Int) : Int) = (30339005988320069811102773946157115909606604077833942141451361194854966497065471653544695791919315998835868303707426155 : Int) * 68719476736 * ((11 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanH0) = N3.frac (30339005988320069811102773946157115909606604077833942141451361194854966497065471653544695791919315998835868303707426155) (((11 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1174498605 : Int) * (6890172000623071403292521194737966607322388940807942895202294281486358018461130964675431693590852304931640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8092497402941856493982458550152675120836728596246356503334755826405204819213162564733598801895243472903246534423828125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanP6) = N3.frac (8092497402941856493982458550152675120836728596246356503334755826405204819213162564733598801895243472903246534423828125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8092497402941856493982458550152675120836728596246356503334755826405204819213162564733598801895243472903246534423828125 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (8092497402941856493982458550152675120836728596246356503334755826405204819213162564733598801895243472903246534423828125 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanP6) / (13 : Rat)) = N3.frac (8092497402941856493982458550152675120836728596246356503334755826405204819213162564733598801895243472903246534423828125) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((30339005988320069811102773946157115909606604077833942141451361194854966497065471653544695791919315998835868303707426155 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (8092497402941856493982458550152675120836728596246356503334755826405204819213162564733598801895243472903246534423828125 : Int) * ((11 * 2 ^ 396 : Nat) : Int)) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * ((11 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanH0) - ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanP6) / (13 : Rat))) = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((30339005988320069811102773946157115909606604077833942141451361194854966497065471653544695791919315998835868303707426155 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (8092497402941856493982458550152675120836728596246356503334755826405204819213162564733598801895243472903246534423828125 : Int) * ((11 * 2 ^ 396 : Nat) : Int)) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (1862534765036713982628641362580637872450245424204760933418942873427979445458777313420834594399061057786770002698515755510105362361031152154815 : Int) * ((11 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanH0) + ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanP6) / (13 : Rat))) = N3.frac (1862534765036713982628641362580637872450245424204760933418942873427979445458777313420834594399061057786770002698515755510105362361031152154815) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18791977681 : Int) * 68719476736 - (1174498605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G017082F03AtanUp - q11EdgeS001G017082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((1862534765036713982628641362580637872450245424204760933418942873427979445458777313420834594399061057786770002698515755510105362361031152154815 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 468 : Nat) : Int)) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * ((143 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanH0) + ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F03AtanUp - q11EdgeS001G017082F03AtanDown)) = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082F03AtanSeries.lo = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3187848effa2f895
  have hBridge52 : q11EdgeS001G017082F03AtanSeries.hi = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc3e76521f8faf7b
  have hInt53 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanH0) - ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanP6) / (13 : Rat))) = q11EdgeS001G017082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanH0) + ((q11EdgeS001G017082F03AtanDown * q11EdgeS001G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F03AtanUp - q11EdgeS001G017082F03AtanDown)) = q11EdgeS001G017082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d40bc04261fb4d1 : q11EdgeS001G017082F03AtanShifted.lo = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3327a331ecb42ce2 : q11EdgeS001G017082F03AtanShifted.hi = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanShifted_exact : atanS q11EdgeS001G017082F03AtanReduced = q11EdgeS001G017082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082F03AtanReduced q11EdgeS001G017082F03AtanRatio q11EdgeS001G017082F03AtanIndex q11EdgeS001G017082F03AtanSeries q11EdgeS001G017082F03AtanShifted
    q11EdgeS001G017082F03AtanIndex_exact q11EdgeS001G017082F03AtanRatio_exact q11EdgeS001G017082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F03AtanSeries.lo = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3187848effa2f895
  have hBridge5 : q11EdgeS001G017082F03AtanSeries.hi = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc3e76521f8faf7b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 468 : Nat) : Int) + (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * 1) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * 1 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082F03AtanSeries.lo) = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 468 : Nat) : Int) + (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * 1) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * 1 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082F03AtanSeries.hi) = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082F03AtanShifted.lo = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d40bc04261fb4d1
  have hBridge17 : q11EdgeS001G017082F03AtanShifted.hi = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3327a331ecb42ce2
  have hInt18 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082F03AtanSeries.lo) = q11EdgeS001G017082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082F03AtanSeries.hi) = q11EdgeS001G017082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8ee1cd7bc663cf58 : q11EdgeS001G017082F03AtanPositive.lo = N3.frac (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22864abcb22e4bbf : q11EdgeS001G017082F03AtanPositive.hi = N3.frac (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F03AtanPositive_exact : atanP q11EdgeS001G017082F03AtanMagnitude = q11EdgeS001G017082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082F03AtanMagnitude q11EdgeS001G017082F03AtanReduced q11EdgeS001G017082F03AtanShifted q11EdgeS001G017082F03AtanPositive
    q11EdgeS001G017082F03AtanReduced_exact q11EdgeS001G017082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F03AtanMagnitude = N3.frac (7391154696602324487789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (7391154696602324487789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7264830962877324487788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082F03AtanShifted.lo = N3.frac (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d40bc04261fb4d1
  have hBridge24 : q11EdgeS001G017082F03AtanShifted.hi = N3.frac (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3327a331ecb42ce2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 468 : Nat) : Int) - (1862534765135836924193460493810566179533360666602613558863628315990324090465750025174885710422740142804992992615497491301975540053916978297023 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) = (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409 : Int) * 100000000000000000000 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F03AtanShifted.hi) = N3.frac (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 468 : Nat) : Int) - (1862534765036713982628463327637773151607377810116657574566284465398862025615703948792653679893038368210345863524874060153701490937273827936065 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) = (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063 : Int) * 200000000000000000000 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F03AtanShifted.lo) = N3.frac (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082F03AtanPositive.lo = N3.frac (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ee1cd7bc663cf58
  have hBridge46 : q11EdgeS001G017082F03AtanPositive.hi = N3.frac (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_22864abcb22e4bbf
  have hInt47 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) = (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F03AtanShifted.hi) = q11EdgeS001G017082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) = (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F03AtanShifted.lo) = q11EdgeS001G017082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082F03AtanValue_exact : atanI q11EdgeS001G017082F03AtanArgument = q11EdgeS001G017082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082F03AtanArgument q11EdgeS001G017082F03AtanMagnitude q11EdgeS001G017082F03AtanPositive q11EdgeS001G017082F03AtanValue
    q11EdgeS001G017082F03AtanMagnitude_exact q11EdgeS001G017082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F03AtanArgument = N3.frac (7391154696602324487789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (7391154696602324487789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7391154696602324487789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F03AtanPositive.lo = N3.frac (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ee1cd7bc663cf58
  have hBridge10 : q11EdgeS001G017082F03AtanPositive.hi = N3.frac (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_22864abcb22e4bbf
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1708318677947 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) ≤ (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4298166312953707504681736959766568667188782742791808210980256685659204306633570531841024278471825920396579604943985224908781537853690364636632055652374544384 rfl
  have hInt13 : (16148907898737959306439141333189731159115770517992071422657271225837645250423929398210447581216518771076246686434102791290582777060846004430601919905017559409 : Int) * 1099511627776 < ((1708318677947 : Int)+1) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6095627444473471030173593493031896174068288715036840051045053162623937513388019771723507746734993067122324454025621119540763265435499216163367944347625455615 rfl
  have hBridge14 : (rdn q11EdgeS001G017082F03AtanPositive.lo) = N3.frac (1708318677947) 1099511627776 := root129_rdn_cert (1708318677947 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1708318677949 : Int)-1) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) < (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4298166370112861286490590515228399492327605564442662900073871393922262934452317900104738963682760646684788080057111960358784363331970111470324829898709925887 rfl
  have hInt17 : (16148907898747412406844827835677122734537504946944253824101386158721829963677915627282627300796525344591392108962730826118874209083279175461870449280350226063 : Int) * 1099511627776 ≤ (1708318677949 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6095627387314317248364739937570065348929465893385985361951438454360878885569272403459793061524058340834115978912494384090760439957219469329675170101290074112 rfl
  have hBridge18 : (rup q11EdgeS001G017082F03AtanPositive.hi) = N3.frac (1708318677949) 1099511627776 := root129_rup_cert (1708318677949 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082F03AtanValue.lo = N3.frac (1708318677947) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082F03AtanValue.hi = N3.frac (1708318677949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708318677947 : Int) * 1099511627776 = (1708318677947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082F03AtanPositive.lo) = q11EdgeS001G017082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708318677949 : Int) * 1099511627776 = (1708318677949 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082F03AtanPositive.hi) = q11EdgeS001G017082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082F03 : EV := ⟨⟨((5203253050381 : Rat) / 1099511627776), ((5203253050385 : Rat) / 1099511627776)⟩, ⟨((1952007900587 : Rat) / 1099511627776), ((3904015801175 : Rat) / 2199023255552)⟩, ⟨((1708318677947 : Rat) / 1099511627776), ((1708318677949 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082F03AtU_exact : edge q11EdgeS001G017082F03U q11EdgeS001G017082Y = q11EdgeS001G017082F03 := by
  refine q11Edge082_exact q11EdgeS001G017082F03U q11EdgeS001G017082Y q11EdgeS001G017082F03LogArgument q11EdgeS001G017082F03AtanArgument q11EdgeS001G017082F03LogValue q11EdgeS001G017082F03AtanValue q11EdgeS001G017082F03
    q11EdgeS001G017082F03LogArgument_exact q11EdgeS001G017082F03AtanArgument_exact q11EdgeS001G017082F03LogValue_exact q11EdgeS001G017082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F03U = N3.frac (7391154696602324487789) (1252434383128044805000) := rfl
  have hBridge5 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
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
  have hInt17 : 0 < (1252434383128044805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252434383128044804999 rfl
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (7391154696602324487789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7391154696602324487789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082F03LogValue.lo = N3.frac (1952007900587) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G017082F03LogValue.hi = N3.frac (3904015801175) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952007900587 : Int) * (1099511627776 : Int) = (1952007900587 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.lo) = N3.frac (1952007900587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904015801175 : Int) * (2199023255552 : Int) = (3904015801175 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.hi) = N3.frac (3904015801175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082F03AtanValue.lo = N3.frac (1708318677947) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082F03AtanValue.hi = N3.frac (1708318677949) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952007900587 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852496272811 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.lo) - (1 : Rat)) = N3.frac (852496272811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7391154696602324487789 : Int) * (852496272811 : Int) * (1377066167275746974181810503680000 : Int) = (6300931830622999151318917182204879 : Int) * 1252434383128044805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.lo) - (1 : Rat))) = N3.frac (6300931830622999151318917182204879) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1708318677947 : Int) * (4303331772736709294318157824 : Int) = (674378730595065180195546875 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.lo) = N3.frac (674378730595065180195546875) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377066167275746974181810503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6300931830622999151318917182204879 : Int) * 4303331772736709294318157824 + (674378730595065180195546875 : Int) * 1377066167275746974181810503680000) * (1377066167275746974181810503680000 : Int) = (6516733024413420008981492182204879 : Int) * 1377066167275746974181810503680000 * 4303331772736709294318157824 := rfl
  have hBridge57 : ((q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.lo)) = N3.frac (6516733024413420008981492182204879) (1377066167275746974181810503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904015801175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704992545623 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704992545623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7391154696602324487789 : Int) * (1704992545623 : Int) * (2754132334551493948363621007360000 : Int) = (12601863661253389457334436688897547 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.hi) - (1 : Rat))) = N3.frac (12601863661253389457334436688897547) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (331025520979746868793704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1708318677949 : Int) * (331025520979746868793704448 : Int) = (51875286968911900271640625 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.hi) = N3.frac (51875286968911900271640625) (331025520979746868793704448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (331025520979746868793704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12601863661253389457334436688897547 : Int) * 331025520979746868793704448 + (51875286968911900271640625 : Int) * 2754132334551493948363621007360000) * (2754132334551493948363621007360000 : Int) = (13033466048834736467594486688897547 : Int) * 2754132334551493948363621007360000 * 331025520979746868793704448 := rfl
  have hBridge77 : ((q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.hi)) = N3.frac (13033466048834736467594486688897547) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377066167275746974181810503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5203253050381 : Int) * 1377066167275746974181810503680000 ≤ (6516733024413420008981492182204879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 412137482572654155238864117039104 rfl
  have hInt80 : (6516733024413420008981492182204879 : Int) * 1099511627776 < ((5203253050381 : Int)+1) * 1377066167275746974181810503680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 964928684703092818942946386640895 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.lo))) = N3.frac (5203253050381) 1099511627776 := root129_rdn_cert (5203253050381 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5203253050385 : Int)-1) * 2754132334551493948363621007360000 < (13033466048834736467594486688897547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1244116149475142631283494037225471 rfl
  have hInt84 : (13033466048834736467594486688897547 : Int) * 1099511627776 ≤ (5203253050385 : Int) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1510016185076351317080126970134528 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.hi))) = N3.frac (5203253050385) 1099511627776 := root129_rup_cert (5203253050385 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082F03.g.lo = N3.frac (5203253050381) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5203253050381 : Int) * 1099511627776 = (5203253050381 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.lo))) = q11EdgeS001G017082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082F03.g.hi = N3.frac (5203253050385) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5203253050385 : Int) * 1099511627776 = (5203253050385 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F03AtanValue.hi))) = q11EdgeS001G017082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082F03.l.lo = N3.frac (1952007900587) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952007900587 : Int) * 1099511627776 = (1952007900587 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.lo) = q11EdgeS001G017082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082F03.l.hi = N3.frac (3904015801175) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904015801175 : Int) * 2199023255552 = (3904015801175 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F03LogValue.hi) = q11EdgeS001G017082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082F03.a.lo = N3.frac (1708318677947) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708318677947 : Int) * 1099511627776 = (1708318677947 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082F03AtanValue.lo = q11EdgeS001G017082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082F03.a.hi = N3.frac (1708318677949) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708318677949 : Int) * 1099511627776 = (1708318677949 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082F03AtanValue.hi = q11EdgeS001G017082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082F03_exact : edge (q11EdgeS001G017082X + frequencyEdge 3) q11EdgeS001G017082Y = q11EdgeS001G017082F03 := by
  rw [q11EdgeS001G017082F03U_exact]
  exact q11EdgeS001G017082F03AtU_exact

end Li2Lean.P0.Q11Data
end
