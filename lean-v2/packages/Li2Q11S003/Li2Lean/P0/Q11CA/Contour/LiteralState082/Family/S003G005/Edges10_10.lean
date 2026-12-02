/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G005.Coordinates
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
def q11EdgeS003G005082F01U : Rat := ((195949209355805172989 : Rat) / 50466150063568805000)
def q11EdgeS003G005082F01LogArgument : Rat := ((38518319524583224052227752527732215194121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082F01AtanArgument : Rat := ((195949209355805172989 : Rat) / 11055626505000000000)
theorem q11EdgeS003G005082F01U_exact : q11EdgeS003G005082X + frequencyEdge 1 = q11EdgeS003G005082F01U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 2 + (3 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (195949209355805172989 : Int) * 50466150063568805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G005082X + frequencyEdge 1) = N3.frac (195949209355805172989) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082F01U = N3.frac (195949209355805172989) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (195949209355805172989 : Int) * 50466150063568805000 = (195949209355805172989 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X + frequencyEdge 1) = q11EdgeS003G005082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082F01LogArgument_exact : q11EdgeS003G005082F01U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082F01LogArgument := by
  have hBridge1 : q11EdgeS003G005082F01U = N3.frac (195949209355805172989) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (195949209355805172989 : Int) * (195949209355805172989 : Int) * (2546832302238645700942492969128025000000 : Int) = (38396092647165165537202752527732215194121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082F01U * q11EdgeS003G005082F01U) = N3.frac (38396092647165165537202752527732215194121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01U ^ 2) = (q11EdgeS003G005082F01U * q11EdgeS003G005082F01U) := pow_two q11EdgeS003G005082F01U
  have hBridge8 : (q11EdgeS003G005082F01U ^ 2) = N3.frac (38396092647165165537202752527732215194121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt10 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2211125301000000 : Int) * (2211125301000000 : Int) * (101873292089545828037699718765121 : Int) = (4889075096722340601000000000000 : Int) * 10093230012713761 * 10093230012713761 := rfl
  have hBridge14 : (q11EdgeS003G005082Y * q11EdgeS003G005082Y) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G005082Y ^ 2) = (q11EdgeS003G005082Y * q11EdgeS003G005082Y) := pow_two q11EdgeS003G005082Y
  have hBridge16 : (q11EdgeS003G005082Y ^ 2) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := hBridge15.trans hBridge14
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38396092647165165537202752527732215194121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (38518319524583224052227752527732215194121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082F01U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (38518319524583224052227752527732215194121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082F01LogArgument = N3.frac (38518319524583224052227752527732215194121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38518319524583224052227752527732215194121 : Int) * 2546832302238645700942492969128025000000 = (38518319524583224052227752527732215194121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082F01U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082F01AtanArgument_exact : q11EdgeS003G005082F01U / q11EdgeS003G005082Y = q11EdgeS003G005082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G005082F01U = N3.frac (195949209355805172989) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (195949209355805172989 : Int) * 10093230012713761 * (11055626505000000000 : Int) = (195949209355805172989 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082F01U / q11EdgeS003G005082Y) = N3.frac (195949209355805172989) (11055626505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082F01AtanArgument = N3.frac (195949209355805172989) (11055626505000000000) := rfl
  have hInt10 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195949209355805172989 : Int) * 11055626505000000000 = (195949209355805172989 : Int) * 11055626505000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082F01U / q11EdgeS003G005082Y) = q11EdgeS003G005082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082F01LogK : Int := 4
def q11EdgeS003G005082F01LogDown : Rat := ((1039314115873 : Rat) / 1099511627776)
def q11EdgeS003G005082F01LogUp : Rat := ((519657057937 : Rat) / 549755813888)
def q11EdgeS003G005082F01LogY : Rat := ((-60197511903 : Rat) / 2138825743649)
theorem q11EdgeS003G005082F01LogK_exact : logRed q11EdgeS003G005082F01LogArgument = q11EdgeS003G005082F01LogK := by
  have hBridge1 : q11EdgeS003G005082F01LogArgument = N3.frac (38518319524583224052227752527732215194121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1147650330296139692197596847635918987719 : Int) * 38518319524583224052227752527732215194121 + (17357076116077151862646841430238896742776 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082F01LogArgument.num = (38518319524583224052227752527732215194121 : Int) ∧ q11EdgeS003G005082F01LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (-1147650330296139692197596847635918987719) (17357076116077151862646841430238896742776) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 38518319524583224052227752527732215194121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38518319524583224052227752527732215194121 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38518319524583224052227752527732215194121 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40749316835818331215079887506048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38518319524583224052227752527732215194121 : Int) * 1 * (40749316835818331215079887506048400000000 : Int) = (38518319524583224052227752527732215194121 : Int) * 2546832302238645700942492969128025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082F01LogArgument / pow2z (4 : Int)) = N3.frac (38518319524583224052227752527732215194121) (40749316835818331215079887506048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40749316835818331215079887506048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40749316835818331215079887506048399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (38518319524583224052227752527732215194121 : Int) * 3 ≤ (4 : Int) * 40749316835818331215079887506048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47442308769523652703636292440996954417637 rfl
  have hBridge42 : (q11EdgeS003G005082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40749316835818331215079887506048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40749316835818331215079887506048399999999 rfl
  have hInt45 : (2 : Int) * 40749316835818331215079887506048400000000 ≤ (38518319524583224052227752527732215194121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34056324902113009726523482571099845582363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 130 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G005082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38518319524583224052227752527732215194121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G005082F01LogDown_exact : rdn (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK) = q11EdgeS003G005082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogArgument = N3.frac (38518319524583224052227752527732215194121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40749316835818331215079887506048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38518319524583224052227752527732215194121 : Int) * 1 * (40749316835818331215079887506048400000000 : Int) = (38518319524583224052227752527732215194121 : Int) * 2546832302238645700942492969128025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK) = N3.frac (38518319524583224052227752527732215194121) (40749316835818331215079887506048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40749316835818331215079887506048400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039314115873 : Int) * 40749316835818331215079887506048400000000 ≤ (38518319524583224052227752527732215194121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23300320400019932435954723976047335504896 rfl
  have hInt18 : (38518319524583224052227752527732215194121 : Int) * 1099511627776 < ((1039314115873 : Int)+1) * 40749316835818331215079887506048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17448996435798398779125163530001064495103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK)) = N3.frac (1039314115873) 1099511627776 := root129_rdn_cert (1039314115873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F01LogDown = N3.frac (1039314115873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039314115873 : Int) * 1099511627776 = (1039314115873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK)) = q11EdgeS003G005082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F01LogUp_exact : rup (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK) = q11EdgeS003G005082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogArgument = N3.frac (38518319524583224052227752527732215194121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40749316835818331215079887506048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38518319524583224052227752527732215194121 : Int) * 1 * (40749316835818331215079887506048400000000 : Int) = (38518319524583224052227752527732215194121 : Int) * 2546832302238645700942492969128025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK) = N3.frac (38518319524583224052227752527732215194121) (40749316835818331215079887506048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40749316835818331215079887506048400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039314115874 : Int)-1) * 40749316835818331215079887506048400000000 < (38518319524583224052227752527732215194121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23300320400019932435954723976047335504895 rfl
  have hInt18 : (38518319524583224052227752527732215194121 : Int) * 1099511627776 ≤ (1039314115874 : Int) * 40749316835818331215079887506048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17448996435798398779125163530001064495104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK)) = N3.frac (1039314115874) 1099511627776 := root129_rup_cert (1039314115874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F01LogUp = N3.frac (519657057937) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039314115874 : Int) * 549755813888 = (519657057937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082F01LogArgument / pow2z q11EdgeS003G005082F01LogK)) = q11EdgeS003G005082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F01LogY_exact : logCoordinate q11EdgeS003G005082F01LogDown = q11EdgeS003G005082F01LogY := by
  have hBridge1 : q11EdgeS003G005082F01LogDown = N3.frac (1039314115873) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1039314115873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-60197511903 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082F01LogDown - (1 : Rat)) = N3.frac (-60197511903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1039314115873 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2138825743649 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082F01LogDown + (1 : Rat)) = N3.frac (2138825743649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60197511903 : Int) * 1099511627776 * (2138825743649 : Int) = (-60197511903 : Int) * 1099511627776 * (2138825743649 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082F01LogDown - (1 : Rat)) / (q11EdgeS003G005082F01LogDown + (1 : Rat))) = N3.frac (-60197511903) (2138825743649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082F01LogDown = ((q11EdgeS003G005082F01LogDown - (1 : Rat)) / (q11EdgeS003G005082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082F01LogDown = N3.frac (-60197511903) (2138825743649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt23 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60197511903 : Int) * 2138825743649 = (-60197511903 : Int) * 2138825743649 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082F01LogDown = q11EdgeS003G005082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082F01LogH0 : Rat := ((110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836 : Rat) / 110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055)
def q11EdgeS003G005082F01LogH1 : Rat := ((24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727 : Rat) / 72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165)
def q11EdgeS003G005082F01LogH2 : Rat := ((1053636764954532757984873967081472185714020281268222751719222070444132325536 : Rat) / 5265202831377728771180202154514725474766377364811270914583368771714214408055)
def q11EdgeS003G005082F01LogH3 : Rat := ((32905153609745072835589771268550617156104801830865 : Rat) / 230194157266298605742613107669894222585933353814411)
def q11EdgeS003G005082F01LogH4 : Rat := ((50352944842606482942319892 : Rat) / 452882980607874088519684899)
def q11EdgeS003G005082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F01LogP1 : Rat := ((3623740439311826681409 : Rat) / 4574575561695697863835201)
def q11EdgeS003G005082F01LogP2 : Rat := ((13131494771503870631859161476340549986225281 : Rat) / 20926741569663509612964827969990383871448486710401)
def q11EdgeS003G005082F01LogP3 : Rat := ((47585128632110391290230211913777290991626174495580869036888500929 : Rat) / 95730960570504159476003675536631372268479588451114016628788523122076625601)
def q11EdgeS003G005082F01LogP4 : Rat := ((172436154934033491576291975483671295350930166386331722724994780478067551078842883528961 : Rat) / 437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801)
def q11EdgeS003G005082F01LogP5 : Rat := ((624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049 : Rat) / 2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001)
def q11EdgeS003G005082F01LogP6 : Rat := ((2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041 : Rat) / 9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201)
theorem q11EdgeS003G005082F01LogH6_exact : hsum (q11EdgeS003G005082F01LogY ^ 2) 6 0 = q11EdgeS003G005082F01LogH6 := by
  have hBridge1 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt2 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge6 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge8 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082F01LogH5_exact : hsum (q11EdgeS003G005082F01LogY ^ 2) 5 1 = q11EdgeS003G005082F01LogH5 := by
  have hBridge1 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt2 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge6 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge8 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3623740439311826681409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4574575561695697863835201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH6)) = q11EdgeS003G005082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 5 0 q11EdgeS003G005082F01LogH6 q11EdgeS003G005082F01LogH5 q11EdgeS003G005082F01LogH6_exact hBridge32
theorem q11EdgeS003G005082F01LogH4_exact : hsum (q11EdgeS003G005082F01LogY ^ 2) 4 2 = q11EdgeS003G005082F01LogH4 := by
  have hBridge1 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt2 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge6 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge8 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogH4 = N3.frac (50352944842606482942319892) (452882980607874088519684899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50320331178652676502187211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3623740439311826681409 : Int) * (1 : Int) * (50320331178652676502187211 : Int) = (3623740439311826681409 : Int) * 4574575561695697863835201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH5) = N3.frac (3623740439311826681409) (50320331178652676502187211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50320331178652676502187211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (452882980607874088519684899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50320331178652676502187211 + (3623740439311826681409 : Int) * 9) * (452882980607874088519684899 : Int) = (50352944842606482942319892 : Int) * 9 * 50320331178652676502187211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH5)) = N3.frac (50352944842606482942319892) (452882980607874088519684899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (452882980607874088519684899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (452882980607874088519684899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50352944842606482942319892 : Int) * 452882980607874088519684899 = (50352944842606482942319892 : Int) * 452882980607874088519684899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH5)) = q11EdgeS003G005082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 4 1 q11EdgeS003G005082F01LogH5 q11EdgeS003G005082F01LogH4 q11EdgeS003G005082F01LogH5_exact hBridge32
theorem q11EdgeS003G005082F01LogH3_exact : hsum (q11EdgeS003G005082F01LogY ^ 2) 3 3 = q11EdgeS003G005082F01LogH3 := by
  have hBridge1 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt2 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge6 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge8 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogH3 = N3.frac (32905153609745072835589771268550617156104801830865) (230194157266298605742613107669894222585933353814411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F01LogH4 = N3.frac (50352944842606482942319892) (452882980607874088519684899) := rfl
  have hInt19 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (452882980607874088519684899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230194157266298605742613107669894222585933353814411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3623740439311826681409 : Int) * (50352944842606482942319892 : Int) * (230194157266298605742613107669894222585933353814411 : Int) = (20274000273843443787898744280013929542894143092 : Int) * 4574575561695697863835201 * 452882980607874088519684899 := rfl
  have hBridge23 : ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH4) = N3.frac (20274000273843443787898744280013929542894143092) (230194157266298605742613107669894222585933353814411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230194157266298605742613107669894222585933353814411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (230194157266298605742613107669894222585933353814411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230194157266298605742613107669894222585933353814411 + (20274000273843443787898744280013929542894143092 : Int) * 7) * (230194157266298605742613107669894222585933353814411 : Int) = (32905153609745072835589771268550617156104801830865 : Int) * 7 * 230194157266298605742613107669894222585933353814411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH4)) = N3.frac (32905153609745072835589771268550617156104801830865) (230194157266298605742613107669894222585933353814411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (230194157266298605742613107669894222585933353814411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (230194157266298605742613107669894222585933353814411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32905153609745072835589771268550617156104801830865 : Int) * 230194157266298605742613107669894222585933353814411 = (32905153609745072835589771268550617156104801830865 : Int) * 230194157266298605742613107669894222585933353814411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH4)) = q11EdgeS003G005082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 3 2 q11EdgeS003G005082F01LogH4 q11EdgeS003G005082F01LogH3 q11EdgeS003G005082F01LogH4_exact hBridge32
theorem q11EdgeS003G005082F01LogH2_exact : hsum (q11EdgeS003G005082F01LogY ^ 2) 2 4 = q11EdgeS003G005082F01LogH2 := by
  have hBridge1 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt2 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge6 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge8 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogH2 = N3.frac (1053636764954532757984873967081472185714020281268222751719222070444132325536) (5265202831377728771180202154514725474766377364811270914583368771714214408055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F01LogH3 = N3.frac (32905153609745072835589771268550617156104801830865) (230194157266298605742613107669894222585933353814411) := rfl
  have hInt19 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (230194157266298605742613107669894222585933353814411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1053040566275545754236040430902945094953275472962254182916673754342842881611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3623740439311826681409 : Int) * (32905153609745072835589771268550617156104801830865 : Int) * (1053040566275545754236040430902945094953275472962254182916673754342842881611 : Int) = (119239735797400749766707235705418152148961661193713760509663220257888785 : Int) * 4574575561695697863835201 * 230194157266298605742613107669894222585933353814411 := rfl
  have hBridge23 : ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH3) = N3.frac (119239735797400749766707235705418152148961661193713760509663220257888785) (1053040566275545754236040430902945094953275472962254182916673754342842881611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1053040566275545754236040430902945094953275472962254182916673754342842881611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5265202831377728771180202154514725474766377364811270914583368771714214408055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1053040566275545754236040430902945094953275472962254182916673754342842881611 + (119239735797400749766707235705418152148961661193713760509663220257888785 : Int) * 5) * (5265202831377728771180202154514725474766377364811270914583368771714214408055 : Int) = (1053636764954532757984873967081472185714020281268222751719222070444132325536 : Int) * 5 * 1053040566275545754236040430902945094953275472962254182916673754342842881611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH3)) = N3.frac (1053636764954532757984873967081472185714020281268222751719222070444132325536) (5265202831377728771180202154514725474766377364811270914583368771714214408055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5265202831377728771180202154514725474766377364811270914583368771714214408055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5265202831377728771180202154514725474766377364811270914583368771714214408055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1053636764954532757984873967081472185714020281268222751719222070444132325536 : Int) * 5265202831377728771180202154514725474766377364811270914583368771714214408055 = (1053636764954532757984873967081472185714020281268222751719222070444132325536 : Int) * 5265202831377728771180202154514725474766377364811270914583368771714214408055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH3)) = q11EdgeS003G005082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 2 3 q11EdgeS003G005082F01LogH3 q11EdgeS003G005082F01LogH2 q11EdgeS003G005082F01LogH3_exact hBridge32
theorem q11EdgeS003G005082F01LogH1_exact : hsum (q11EdgeS003G005082F01LogY ^ 2) 1 5 = q11EdgeS003G005082F01LogH1 := by
  have hBridge1 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt2 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge6 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge8 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogH1 = N3.frac (24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727) (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F01LogH2 = N3.frac (1053636764954532757984873967081472185714020281268222751719222070444132325536) (5265202831377728771180202154514725474766377364811270914583368771714214408055) := rfl
  have hInt19 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5265202831377728771180202154514725474766377364811270914583368771714214408055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24086068199791552358776051824955802045712758412048703691404322995191876776355942535767157074286944055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3623740439311826681409 : Int) * (1053636764954532757984873967081472185714020281268222751719222070444132325536 : Int) * (24086068199791552358776051824955802045712758412048703691404322995191876776355942535767157074286944055 : Int) = (3818106153511430407286274447526088962399745563299153674496392456765704165893619356112352547160224 : Int) * 4574575561695697863835201 * 5265202831377728771180202154514725474766377364811270914583368771714214408055 := rfl
  have hBridge23 : ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH2) = N3.frac (3818106153511430407286274447526088962399745563299153674496392456765704165893619356112352547160224) (24086068199791552358776051824955802045712758412048703691404322995191876776355942535767157074286944055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24086068199791552358776051824955802045712758412048703691404322995191876776355942535767157074286944055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24086068199791552358776051824955802045712758412048703691404322995191876776355942535767157074286944055 + (3818106153511430407286274447526088962399745563299153674496392456765704165893619356112352547160224 : Int) * 3) * (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 : Int) = (24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727 : Int) * 3 * 24086068199791552358776051824955802045712758412048703691404322995191876776355942535767157074286944055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH2)) = N3.frac (24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727) (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727 : Int) * 72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 = (24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727 : Int) * 72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH2)) = q11EdgeS003G005082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 1 4 q11EdgeS003G005082F01LogH2 q11EdgeS003G005082F01LogH1 q11EdgeS003G005082F01LogH2_exact hBridge32
theorem q11EdgeS003G005082F01LogH0_exact : hsum (q11EdgeS003G005082F01LogY ^ 2) 0 6 = q11EdgeS003G005082F01LogH0 := by
  have hBridge1 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt2 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge6 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge8 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F01LogH0 = N3.frac (110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836) (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F01LogH1 = N3.frac (24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727) (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165) := rfl
  have hInt19 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3623740439311826681409 : Int) * (24097522518252086649997910648298380312599957648738601152427812172562173888853623393835494131928424727 : Int) * (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) = (29107722278872484155591554964368635950404171815709750386181590170096141131997734524134040265893681233343456355045822266781 : Int) * 4574575561695697863835201 * 72258204599374657076328155474867406137138275236146111074212968985575630329067827607301471222860832165 := rfl
  have hBridge23 : ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH1) = N3.frac (29107722278872484155591554964368635950404171815709750386181590170096141131997734524134040265893681233343456355045822266781) (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 + (29107722278872484155591554964368635950404171815709750386181590170096141131997734524134040265893681233343456355045822266781 : Int) * 1) * (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) = (110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836 : Int) * 1 * 110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH1)) = N3.frac (110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836) (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836 : Int) * 110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 = (110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836 : Int) * 110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F01LogY ^ 2) * q11EdgeS003G005082F01LogH1)) = q11EdgeS003G005082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 0 5 q11EdgeS003G005082F01LogH1 q11EdgeS003G005082F01LogH0 q11EdgeS003G005082F01LogH1_exact hBridge32
theorem q11EdgeS003G005082F01LogP0_exact : (q11EdgeS003G005082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F01LogP0 := by
  have hBridge1 : q11EdgeS003G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082F01LogP1_exact : (q11EdgeS003G005082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F01LogP1 := by
  have hBridge1 : q11EdgeS003G005082F01LogP1 = N3.frac (3623740439311826681409) (4574575561695697863835201) := rfl
  have hBridge2 : q11EdgeS003G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt4 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge8 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge10 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3623740439311826681409 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 1 * 4574575561695697863835201 := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogP0 * (q11EdgeS003G005082F01LogY ^ 2)) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3623740439311826681409 : Int) * 4574575561695697863835201 = (3623740439311826681409 : Int) * 4574575561695697863835201 := rfl
  have hBridge19 : (q11EdgeS003G005082F01LogP0 * (q11EdgeS003G005082F01LogY ^ 2)) = q11EdgeS003G005082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 0 q11EdgeS003G005082F01LogP0 q11EdgeS003G005082F01LogP1 q11EdgeS003G005082F01LogP0_exact hBridge19
theorem q11EdgeS003G005082F01LogP2_exact : (q11EdgeS003G005082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F01LogP2 := by
  have hBridge1 : q11EdgeS003G005082F01LogP2 = N3.frac (13131494771503870631859161476340549986225281) (20926741569663509612964827969990383871448486710401) := rfl
  have hBridge2 : q11EdgeS003G005082F01LogP1 = N3.frac (3623740439311826681409) (4574575561695697863835201) := rfl
  have hBridge3 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt4 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge8 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge10 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge9.trans hBridge8
  have hInt11 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20926741569663509612964827969990383871448486710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3623740439311826681409 : Int) * (3623740439311826681409 : Int) * (20926741569663509612964827969990383871448486710401 : Int) = (13131494771503870631859161476340549986225281 : Int) * 4574575561695697863835201 * 4574575561695697863835201 := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogP1 * (q11EdgeS003G005082F01LogY ^ 2)) = N3.frac (13131494771503870631859161476340549986225281) (20926741569663509612964827969990383871448486710401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20926741569663509612964827969990383871448486710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20926741569663509612964827969990383871448486710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13131494771503870631859161476340549986225281 : Int) * 20926741569663509612964827969990383871448486710401 = (13131494771503870631859161476340549986225281 : Int) * 20926741569663509612964827969990383871448486710401 := rfl
  have hBridge19 : (q11EdgeS003G005082F01LogP1 * (q11EdgeS003G005082F01LogY ^ 2)) = q11EdgeS003G005082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 1 q11EdgeS003G005082F01LogP1 q11EdgeS003G005082F01LogP2 q11EdgeS003G005082F01LogP1_exact hBridge19
theorem q11EdgeS003G005082F01LogP3_exact : (q11EdgeS003G005082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F01LogP3 := by
  have hBridge1 : q11EdgeS003G005082F01LogP3 = N3.frac (47585128632110391290230211913777290991626174495580869036888500929) (95730960570504159476003675536631372268479588451114016628788523122076625601) := rfl
  have hBridge2 : q11EdgeS003G005082F01LogP2 = N3.frac (13131494771503870631859161476340549986225281) (20926741569663509612964827969990383871448486710401) := rfl
  have hBridge3 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt4 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge8 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge10 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge9.trans hBridge8
  have hInt11 : (20926741569663509612964827969990383871448486710401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95730960570504159476003675536631372268479588451114016628788523122076625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13131494771503870631859161476340549986225281 : Int) * (3623740439311826681409 : Int) * (95730960570504159476003675536631372268479588451114016628788523122076625601 : Int) = (47585128632110391290230211913777290991626174495580869036888500929 : Int) * 20926741569663509612964827969990383871448486710401 * 4574575561695697863835201 := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogP2 * (q11EdgeS003G005082F01LogY ^ 2)) = N3.frac (47585128632110391290230211913777290991626174495580869036888500929) (95730960570504159476003675536631372268479588451114016628788523122076625601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95730960570504159476003675536631372268479588451114016628788523122076625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95730960570504159476003675536631372268479588451114016628788523122076625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47585128632110391290230211913777290991626174495580869036888500929 : Int) * 95730960570504159476003675536631372268479588451114016628788523122076625601 = (47585128632110391290230211913777290991626174495580869036888500929 : Int) * 95730960570504159476003675536631372268479588451114016628788523122076625601 := rfl
  have hBridge19 : (q11EdgeS003G005082F01LogP2 * (q11EdgeS003G005082F01LogY ^ 2)) = q11EdgeS003G005082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 2 q11EdgeS003G005082F01LogP2 q11EdgeS003G005082F01LogP3 q11EdgeS003G005082F01LogP2_exact hBridge19
theorem q11EdgeS003G005082F01LogP4_exact : (q11EdgeS003G005082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F01LogP4 := by
  have hBridge1 : q11EdgeS003G005082F01LogP4 = N3.frac (172436154934033491576291975483671295350930166386331722724994780478067551078842883528961) (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801) := rfl
  have hBridge2 : q11EdgeS003G005082F01LogP3 = N3.frac (47585128632110391290230211913777290991626174495580869036888500929) (95730960570504159476003675536631372268479588451114016628788523122076625601) := rfl
  have hBridge3 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt4 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge8 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge10 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge9.trans hBridge8
  have hInt11 : (95730960570504159476003675536631372268479588451114016628788523122076625601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47585128632110391290230211913777290991626174495580869036888500929 : Int) * (3623740439311826681409 : Int) * (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 : Int) = (172436154934033491576291975483671295350930166386331722724994780478067551078842883528961 : Int) * 95730960570504159476003675536631372268479588451114016628788523122076625601 * 4574575561695697863835201 := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogP3 * (q11EdgeS003G005082F01LogY ^ 2)) = N3.frac (172436154934033491576291975483671295350930166386331722724994780478067551078842883528961) (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172436154934033491576291975483671295350930166386331722724994780478067551078842883528961 : Int) * 437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 = (172436154934033491576291975483671295350930166386331722724994780478067551078842883528961 : Int) * 437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 := rfl
  have hBridge19 : (q11EdgeS003G005082F01LogP3 * (q11EdgeS003G005082F01LogY ^ 2)) = q11EdgeS003G005082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 3 q11EdgeS003G005082F01LogP3 q11EdgeS003G005082F01LogP4 q11EdgeS003G005082F01LogP3_exact hBridge19
theorem q11EdgeS003G005082F01LogP5_exact : (q11EdgeS003G005082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F01LogP5 := by
  have hBridge1 : q11EdgeS003G005082F01LogP5 = N3.frac (624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049) (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001) := rfl
  have hBridge2 : q11EdgeS003G005082F01LogP4 = N3.frac (172436154934033491576291975483671295350930166386331722724994780478067551078842883528961) (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801) := rfl
  have hBridge3 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt4 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge8 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge10 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge9.trans hBridge8
  have hInt11 : (437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172436154934033491576291975483671295350930166386331722724994780478067551078842883528961 : Int) * (3623740439311826681409 : Int) * (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 : Int) = (624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049 : Int) * 437928512723482770159564578635560037194777425673612794389169509003488668661017137013948310441580801 * 4574575561695697863835201 := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogP4 * (q11EdgeS003G005082F01LogY ^ 2)) = N3.frac (624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049) (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049 : Int) * 2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 = (624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049 : Int) * 2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 := rfl
  have hBridge19 : (q11EdgeS003G005082F01LogP4 * (q11EdgeS003G005082F01LogY ^ 2)) = q11EdgeS003G005082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 4 q11EdgeS003G005082F01LogP4 q11EdgeS003G005082F01LogP5 q11EdgeS003G005082F01LogP4_exact hBridge19
theorem q11EdgeS003G005082F01LogP6_exact : (q11EdgeS003G005082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F01LogP6 := by
  have hBridge1 : q11EdgeS003G005082F01LogP6 = N3.frac (2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041) (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201) := rfl
  have hBridge2 : q11EdgeS003G005082F01LogP5 = N3.frac (624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049) (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001) := rfl
  have hBridge3 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hInt4 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge8 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge10 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge9.trans hBridge8
  have hInt11 : (2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (624863867833896734753382910220472540203388347896221604352656884996658210151423297333506177436431215371786049 : Int) * (3623740439311826681409 : Int) * (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 : Int) = (2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041 : Int) * 2003337072074587761990777796699990451186772877646608600216501816219759424642230677807603890244628865079259353426646989576001 * 4574575561695697863835201 := rfl
  have hBridge15 : (q11EdgeS003G005082F01LogP5 * (q11EdgeS003G005082F01LogY ^ 2)) = N3.frac (2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041) (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041 : Int) * 9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 = (2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041 : Int) * 9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 := rfl
  have hBridge19 : (q11EdgeS003G005082F01LogP5 * (q11EdgeS003G005082F01LogY ^ 2)) = q11EdgeS003G005082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01LogY ^ 2) 5 q11EdgeS003G005082F01LogP5 q11EdgeS003G005082F01LogP6 q11EdgeS003G005082F01LogP5_exact hBridge19
def q11EdgeS003G005082F01LogPositive : QI := ⟨((2986585410659 : Rat) / 1099511627776), ((2986585410661 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082F01LogPositive_exact : logPos q11EdgeS003G005082F01LogArgument q11EdgeS003G005082F01LogK = q11EdgeS003G005082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082F01LogArgument q11EdgeS003G005082F01LogK q11EdgeS003G005082F01LogDown q11EdgeS003G005082F01LogUp q11EdgeS003G005082F01LogY q11EdgeS003G005082F01LogH0 q11EdgeS003G005082F01LogP6 q11EdgeS003G005082F01LogPositive
    q11EdgeS003G005082F01LogDown_exact q11EdgeS003G005082F01LogUp_exact q11EdgeS003G005082F01LogY_exact q11EdgeS003G005082F01LogH0_exact q11EdgeS003G005082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F01LogDown = N3.frac (1039314115873) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082F01LogUp = N3.frac (519657057937) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G005082F01LogY = N3.frac (-60197511903) (2138825743649) := rfl
  have hBridge7 : q11EdgeS003G005082F01LogH0 = N3.frac (110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836) (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055) := rfl
  have hBridge8 : q11EdgeS003G005082F01LogP6 = N3.frac (2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041) (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1039314115873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039314115872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2138825743649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138825743648 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60197511903 : Int) * 1 < (0 : Int) * 2138825743649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60197511902 rfl
  have hBridge16 : q11EdgeS003G005082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082F01LogY) = N3.frac (60197511903) (2138825743649) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60197511903) (2138825743649))
  have hInt18 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60197511903 : Int) * (110212646686381199393648370373463843451222912442379182762293781482256864496454685013942348003720481260592607894820630248946836 : Int) * (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 : Int) = (-6634527110764565758494564158153142271495119871656447655972592330361038583828789002426910214909731958969411958582276661460939013324188908 : Int) * 2138825743649 * 110183538964102326909492778818499474815272508270563473011907599892086768355322687279418213963454587579359264438465584426680055 := rfl
  have hBridge22 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0) = N3.frac (-6634527110764565758494564158153142271495119871656447655972592330361038583828789002426910214909731958969411958582276661460939013324188908) (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6634527110764565758494564158153142271495119871656447655972592330361038583828789002426910214909731958969411958582276661460939013324188908 : Int) * (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 : Int) = (-13269054221529131516989128316306284542990239743312895311945184660722077167657578004853820429819463917938823917164553322921878026648377816 : Int) * 1 * 235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) = N3.frac (-13269054221529131516989128316306284542990239743312895311945184660722077167657578004853820429819463917938823917164553322921878026648377816) (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19601090602503632944021719460690294507271251593080220462594209846915375868129536609844497639471067413553831316326391605308696415863668588113134167529583816012449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60197511903 : Int) * (2264344466934492158914926343856381260554376181836373725419919120869501522147616207680699247018220656997062986363016102788833863041 : Int) * (19601090602503632944021719460690294507271251593080220462594209846915375868129536609844497639471067413553831316326391605308696415863668588113134167529583816012449 : Int) = (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023 : Int) * 2138825743649 * 9164416811751422066736853624721907279206866068132491326749578483942391669656897530729398529606012773636009591566161255233338455856257164126728611201 := rfl
  have hBridge32 : ((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) = N3.frac (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023) (19601090602503632944021719460690294507271251593080220462594209846915375868129536609844497639471067413553831316326391605308696415863668588113134167529583816012449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2138825743649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60197511903 : Int) * (-60197511903 : Int) * (4574575561695697863835201 : Int) = (3623740439311826681409 : Int) * 2138825743649 * 2138825743649 := rfl
  have hBridge37 : (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) = N3.frac (3623740439311826681409) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082F01LogY ^ 2) = (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogY) := pow_two q11EdgeS003G005082F01LogY
  have hBridge39 : (q11EdgeS003G005082F01LogY ^ 2) = N3.frac (3623740439311826681409) (4574575561695697863835201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4574575561695697863835201 - (3623740439311826681409 : Int) * 1) * (4574575561695697863835201 : Int) = (4570951821256386037153792 : Int) * 1 * 4574575561695697863835201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2)) = N3.frac (4570951821256386037153792) (4574575561695697863835201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19601090602503632944021719460690294507271251593080220462594209846915375868129536609844497639471067413553831316326391605308696415863668588113134167529583816012449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4574575561695697863835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19585563639682063898894862542557387309108690091763269883366264222305378155474709423806703573216457996703916630832814711608155233200855615942313599299990488875008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4570951821256386037153792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023 : Int) * 4574575561695697863835201 * (19585563639682063898894862542557387309108690091763269883366264222305378155474709423806703573216457996703916630832814711608155233200855615942313599299990488875008 : Int) = (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023 : Int) * 19601090602503632944021719460690294507271251593080220462594209846915375868129536609844497639471067413553831316326391605308696415863668588113134167529583816012449 * (4570951821256386037153792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))) = N3.frac (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023) (19585563639682063898894862542557387309108690091763269883366264222305378155474709423806703573216457996703916630832814711608155233200855615942313599299990488875008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19585563639682063898894862542557387309108690091763269883366264222305378155474709423806703573216457996703916630832814711608155233200855615942313599299990488875008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023 : Int) * (9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 : Int) = (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023 : Int) * 1 * 19585563639682063898894862542557387309108690091763269883366264222305378155474709423806703573216457996703916630832814711608155233200855615942313599299990488875008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2)))) = N3.frac (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023) (9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G005082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G005082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G005082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((519657057937 : Int) * 1099511627776 - (1039314115873 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G005082F01LogUp - q11EdgeS003G005082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039314115873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1039314115873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1039314115873 : Int) = (1 : Int) * 1099511627776 * (1039314115873 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082F01LogUp - q11EdgeS003G005082F01LogDown) / q11EdgeS003G005082F01LogDown) = N3.frac (1) (1039314115873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13269054221529131516989128316306284542990239743312895311945184660722077167657578004853820429819463917938823917164553322921878026648377816 : Int) * 9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 - (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023 : Int) * 235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695) * (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) = (-2756918525465832788898203015510857512873545045930388964220079673275897964881488595145640932579493874732845313896407441536926038508868381598046689020285006070491 : Int) * 235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 * 9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) = N3.frac (-2756918525465832788898203015510857512873545045930388964220079673275897964881488595145640932579493874732845313896407441536926038508868381598046689020285006070491) (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2756918525465832788898203015510857512873545045930388964220079673275897964881488595145640932579493874732845313896407441536926038508868381598046689020285006070491 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520) * (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 : Int) = (12683855403877658750092579608614012204106428063664042803505128158050037853537473090407329801983425541719411528690704716346231515057551106770509657198305880705227085662568522261 : Int) * 48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) + ((q11EdgeS003G005082F01LogK : Rat) * L2.lo)) = N3.frac (12683855403877658750092579608614012204106428063664042803505128158050037853537473090407329801983425541719411528690704716346231515057551106770509657198305880705227085662568522261) (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13269054221529131516989128316306284542990239743312895311945184660722077167657578004853820429819463917938823917164553322921878026648377816 : Int) * 9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 + (136307903000781281657541446148662781854728204584834799734322034951839113589157744784934612945742475257461179357628388526611497965900069277023 : Int) * 235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695) * (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) = (-2756918525465832787535123985503044696298130584443761145672797627427549967538268245627249796687916426883499184438982688962314244932584496331931709361284313300261 : Int) * 235663389662774726467927196573872614820091169404373423060949414171267234478006247287762734132461153988463677565538794011887361951571220695 * 9792781819841031949447431271278693654554345045881634941683132111152689077737354711903351786608228998351958315416407355804077616600427807971156799649995244437504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) = N3.frac (-2756918525465832787535123985503044696298130584443761145672797627427549967538268245627249796687916426883499184438982688962314244932584496331931709361284313300261) (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039314115873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2756918525465832787535123985503044696298130584443761145672797627427549967538268245627249796687916426883499184438982688962314244932584496331931709361284313300261 : Int) * 1039314115873 + (1 : Int) * 48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520) * (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) = (-2756918525418721035321428128919127644850567128270505163298156538197895860840914856712775884210377301630543788325720308444943922691405180907689061916347079114021 : Int) * 48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 * 1039314115873 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) + ((q11EdgeS003G005082F01LogUp - q11EdgeS003G005082F01LogDown) / q11EdgeS003G005082F01LogDown)) = N3.frac (-2756918525418721035321428128919127644850567128270505163298156538197895860840914856712775884210377301630543788325720308444943922691405180907689061916347079114021) (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2756918525418721035321428128919127644850567128270505163298156538197895860840914856712775884210377301630543788325720308444943922691405180907689061916347079114021 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520) * (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 : Int) = (12683855403882151677049960906964208137163443152993329156999105708174743626211483975708530557095488345687876242865247306779258904786649555314672329187360225179627905058873597419 : Int) * 48963909099205159747237156356393468272771725229408174708415660555763445388686773559516758933041144991759791577082036779020388083002139039855783998249976222187520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) + ((q11EdgeS003G005082F01LogUp - q11EdgeS003G005082F01LogDown) / q11EdgeS003G005082F01LogDown)) + ((q11EdgeS003G005082F01LogK : Rat) * L2.hi)) = N3.frac (12683855403882151677049960906964208137163443152993329156999105708174743626211483975708530557095488345687876242865247306779258904786649555314672329187360225179627905058873597419) (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2986585410659 : Int) * 4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 ≤ (12683855403877658750092579608614012204106428063664042803505128158050037853537473090407329801983425541719411528690704716346231515057551106770509657198305880705227085662568522261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2248930550112707447378255078594049713939845873878828538224030513086295566160993536831271461135337766869308867461473117208015719398183706046615978635371820575307384331001921536 rfl
  have hInt115 : (12683855403877658750092579608614012204106428063664042803505128158050037853537473090407329801983425541719411528690704716346231515057551106770509657198305880705227085662568522261 : Int) * 1099511627776 < ((2986585410659 : Int)+1) * 4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2420631703763517046338667333934319071228966422932101209206357036863679007802817723346031751320520939772822134686395685722853200260681177362482074176248531424692615668998078463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) + ((q11EdgeS003G005082F01LogK : Rat) * L2.lo))) = N3.frac (2986585410659) 1099511627776 := root129_rdn_cert (2986585410659 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2986585410661 : Int)-1) * 4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 < (12683855403882151677049960906964208137163443152993329156999105708174743626211483975708530557095488345687876242865247306779258904786649555314672329187360225179627905058873597419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2519393728625465280985566310119469613008720175654499941209518869001849700463256577278495133188909513897081652571234306910525631487795724260219873796827565274894211193602310143 rfl
  have hInt119 : (12683855403882151677049960906964208137163443152993329156999105708174743626211483975708530557095488345687876242865247306779258904786649555314672329187360225179627905058873597419 : Int) * 1099511627776 ≤ (2986585410661 : Int) * 4669562253876224493716922412528368785168812296810929747430387549949974573963811260177303212455858706642131002147868802930868919658864883409098052811620352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2150168525250759212731356102408899172160092121156429806220868680948124873500554682898808079266949192745049349576634496020343288171069159148878179014792786725105788806397689856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) + ((q11EdgeS003G005082F01LogUp - q11EdgeS003G005082F01LogDown) / q11EdgeS003G005082F01LogDown)) + ((q11EdgeS003G005082F01LogK : Rat) * L2.hi))) = N3.frac (2986585410661) 1099511627776 := root129_rup_cert (2986585410661 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082F01LogPositive.lo = N3.frac (2986585410659) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G005082F01LogPositive.hi = N3.frac (2986585410661) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2986585410659 : Int) * 1099511627776 = (2986585410659 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) + ((q11EdgeS003G005082F01LogK : Rat) * L2.lo))) = q11EdgeS003G005082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2986585410661 : Int) * 1099511627776 = (2986585410661 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082F01LogY * q11EdgeS003G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F01LogY) * q11EdgeS003G005082F01LogP6) / ((1 : Rat) - (q11EdgeS003G005082F01LogY ^ 2))))) + ((q11EdgeS003G005082F01LogUp - q11EdgeS003G005082F01LogDown) / q11EdgeS003G005082F01LogDown)) + ((q11EdgeS003G005082F01LogK : Rat) * L2.hi))) = q11EdgeS003G005082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082F01LogValue : QI := ⟨((2986585410659 : Rat) / 1099511627776), ((2986585410661 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082F01LogValue_exact : logI q11EdgeS003G005082F01LogArgument = q11EdgeS003G005082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082F01LogArgument q11EdgeS003G005082F01LogK q11EdgeS003G005082F01LogPositive q11EdgeS003G005082F01LogValue q11EdgeS003G005082F01LogK_exact q11EdgeS003G005082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F01LogArgument = N3.frac (38518319524583224052227752527732215194121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (38518319524583224052227752527732215194121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38518319524583224052227752527732215194120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F01LogPositive.lo = N3.frac (2986585410659) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G005082F01LogPositive.hi = N3.frac (2986585410661) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G005082F01LogValue.lo = N3.frac (2986585410659) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G005082F01LogValue.hi = N3.frac (2986585410661) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2986585410659 : Int) * 1099511627776 = (2986585410659 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G005082F01LogPositive.lo = q11EdgeS003G005082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2986585410661 : Int) * 1099511627776 = (2986585410661 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G005082F01LogPositive.hi = q11EdgeS003G005082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082F01AtanMagnitude : Rat := ((195949209355805172989 : Rat) / 11055626505000000000)
def q11EdgeS003G005082F01AtanReduced : Rat := ((11055626505000000000 : Rat) / 195949209355805172989)
def q11EdgeS003G005082F01AtanRatio : Rat := ((11055626505000000000 : Rat) / 195949209355805172989)
def q11EdgeS003G005082F01AtanDown : Rat := ((62035411801 : Rat) / 1099511627776)
def q11EdgeS003G005082F01AtanUp : Rat := ((31017705901 : Rat) / 549755813888)
def q11EdgeS003G005082F01AtanIndex : Nat := 0
theorem q11EdgeS003G005082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082F01AtanArgument = q11EdgeS003G005082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082F01AtanArgument = N3.frac (195949209355805172989) (11055626505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (0 : Int) * 11055626505000000000 ≤ (195949209355805172989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195949209355805172989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082F01AtanMagnitude = N3.frac (195949209355805172989) (11055626505000000000) := rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195949209355805172989 : Int) * 11055626505000000000 = (195949209355805172989 : Int) * 11055626505000000000 := rfl
  have hBridge11 : q11EdgeS003G005082F01AtanArgument = q11EdgeS003G005082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082F01AtanMagnitude = q11EdgeS003G005082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G005082F01AtanMagnitude = N3.frac (195949209355805172989) (11055626505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (1 : Int) * 11055626505000000000 < (195949209355805172989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184893582850805172988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11055626505000000000 * (195949209355805172989 : Int) = (11055626505000000000 : Int) * 1 * (195949209355805172989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082F01AtanMagnitude) = N3.frac (11055626505000000000) (195949209355805172989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082F01AtanReduced = N3.frac (11055626505000000000) (195949209355805172989) := rfl
  have hInt14 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11055626505000000000 : Int) * 195949209355805172989 = (11055626505000000000 : Int) * 195949209355805172989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082F01AtanMagnitude) = q11EdgeS003G005082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082F01AtanIndex_exact : atIdx q11EdgeS003G005082F01AtanReduced = q11EdgeS003G005082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G005082F01AtanReduced = N3.frac (11055626505000000000) (195949209355805172989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (195949209355805172989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195949209355805172988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11055626505000000000 : Int) * 8 < (1 : Int) * 195949209355805172989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107504197315805172988 rfl
  have hBridge13 : q11EdgeS003G005082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082F01AtanIndex]
theorem q11EdgeS003G005082F01AtanRatio_exact : (q11EdgeS003G005082F01AtanReduced - (q11EdgeS003G005082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082F01AtanReduced * ((q11EdgeS003G005082F01AtanIndex : Rat) / 4)) = q11EdgeS003G005082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G005082F01AtanReduced = N3.frac (11055626505000000000) (195949209355805172989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11055626505000000000 : Int) * 1 - (0 : Int) * 195949209355805172989) * (195949209355805172989 : Int) = (11055626505000000000 : Int) * 195949209355805172989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082F01AtanReduced - ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11055626505000000000) (195949209355805172989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11055626505000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 195949209355805172989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082F01AtanReduced * ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082F01AtanReduced * ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11055626505000000000 : Int) * 1 * (195949209355805172989 : Int) = (11055626505000000000 : Int) * 195949209355805172989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F01AtanReduced - ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F01AtanReduced * ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11055626505000000000) (195949209355805172989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082F01AtanRatio = N3.frac (11055626505000000000) (195949209355805172989) := rfl
  have hInt35 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (195949209355805172989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11055626505000000000 : Int) * 195949209355805172989 = (11055626505000000000 : Int) * 195949209355805172989 := rfl
  have hBridge38 : ((q11EdgeS003G005082F01AtanReduced - ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F01AtanReduced * ((q11EdgeS003G005082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082F01AtanDown_exact : rdn q11EdgeS003G005082F01AtanRatio = q11EdgeS003G005082F01AtanDown := by
  have hBridge1 : q11EdgeS003G005082F01AtanRatio = N3.frac (11055626505000000000) (195949209355805172989) := rfl
  have hInt2 : 0 < (195949209355805172989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62035411801 : Int) * 195949209355805172989 ≤ (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128303966581342956811 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 < ((62035411801 : Int)+1) * 195949209355805172989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67645242774462216177 rfl
  have hBridge5 : (rdn q11EdgeS003G005082F01AtanRatio) = N3.frac (62035411801) 1099511627776 := root129_rdn_cert (62035411801 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62035411801 : Int) * 1099511627776 = (62035411801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082F01AtanRatio) = q11EdgeS003G005082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082F01AtanUp_exact : rup q11EdgeS003G005082F01AtanRatio = q11EdgeS003G005082F01AtanUp := by
  have hBridge1 : q11EdgeS003G005082F01AtanRatio = N3.frac (11055626505000000000) (195949209355805172989) := rfl
  have hInt2 : 0 < (195949209355805172989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62035411802 : Int)-1) * 195949209355805172989 < (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128303966581342956810 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 ≤ (62035411802 : Int) * 195949209355805172989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67645242774462216178 rfl
  have hBridge5 : (rup q11EdgeS003G005082F01AtanRatio) = N3.frac (62035411802) 1099511627776 := root129_rup_cert (62035411802 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F01AtanUp = N3.frac (31017705901) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62035411802 : Int) * 549755813888 = (31017705901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082F01AtanRatio) = q11EdgeS003G005082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082F01AtanH0 : Rat := ((812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G005082F01AtanH1 : Rat := ((223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G005082F01AtanH2 : Rat := ((111058890675546623721758675897221450998705611492099919129668897567088322463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G005082F01AtanH3 : Rat := ((13121032611739222918981857059768221184153974978685 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G005082F01AtanH4 : Rat := ((1205777134991367642835957 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G005082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F01AtanP1 : Rat := ((3848392317319650063601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G005082F01AtanP2 : Rat := ((14810123428004906186883475670194123345087201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G005082F01AtanP3 : Rat := ((56995165218889840503608562350608831569737411650708279670541070801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G005082F01AtanP4 : Rat := ((219339755952739793650610242729089710510704791776390891393415568096907184524622294014401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G005082F01AtanP5 : Rat := ((844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G005082F01AtanP6 : Rat := ((3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G005082F01AtanH6_exact : hsum (-q11EdgeS003G005082F01AtanDown ^ 2) 6 0 = q11EdgeS003G005082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge8 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (-3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082F01AtanH5_exact : hsum (-q11EdgeS003G005082F01AtanDown ^ 2) 5 1 = q11EdgeS003G005082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge8 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (-3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3848392317319650063601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH6)) = q11EdgeS003G005082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F01AtanDown ^ 2) 5 0 q11EdgeS003G005082F01AtanH6 q11EdgeS003G005082F01AtanH5 q11EdgeS003G005082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfdaac64ea0dea80 : q11EdgeS003G005082F01AtanH4 = N3.frac (1205777134991367642835957) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanH4_exact : hsum (-q11EdgeS003G005082F01AtanDown ^ 2) 4 2 = q11EdgeS003G005082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge8 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (-3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F01AtanH4 = N3.frac (1205777134991367642835957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfdaac64ea0dea80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3848392317319650063601 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-349853847029059096691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH5) = N3.frac (-349853847029059096691) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-349853847029059096691 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205777134991367642835957 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH5)) = N3.frac (1205777134991367642835957) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205777134991367642835957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205777134991367642835957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH5)) = q11EdgeS003G005082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F01AtanDown ^ 2) 4 1 q11EdgeS003G005082F01AtanH5 q11EdgeS003G005082F01AtanH4 q11EdgeS003G005082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cd09f9daef26499 : q11EdgeS003G005082F01AtanH3 = N3.frac (13121032611739222918981857059768221184153974978685) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanH3_exact : hsum (-q11EdgeS003G005082F01AtanDown ^ 2) 3 3 = q11EdgeS003G005082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge8 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (-3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F01AtanH3 = N3.frac (13121032611739222918981857059768221184153974978685) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cd09f9daef26499
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F01AtanH4 = N3.frac (1205777134991367642835957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfdaac64ea0dea80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3848392317319650063601 : Int) * (1205777134991367642835957 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4640303462700477835900919239760856107059701157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH4) = N3.frac (-4640303462700477835900919239760856107059701157) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4640303462700477835900919239760856107059701157 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13121032611739222918981857059768221184153974978685 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH4)) = N3.frac (13121032611739222918981857059768221184153974978685) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13121032611739222918981857059768221184153974978685 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13121032611739222918981857059768221184153974978685 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH4)) = q11EdgeS003G005082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F01AtanDown ^ 2) 3 2 q11EdgeS003G005082F01AtanH4 q11EdgeS003G005082F01AtanH3 q11EdgeS003G005082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff9e811c6e47485b : q11EdgeS003G005082F01AtanH2 = N3.frac (111058890675546623721758675897221450998705611492099919129668897567088322463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanH2_exact : hsum (-q11EdgeS003G005082F01AtanDown ^ 2) 2 4 = q11EdgeS003G005082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge8 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (-3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F01AtanH2 = N3.frac (111058890675546623721758675897221450998705611492099919129668897567088322463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff9e811c6e47485b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F01AtanH3 = N3.frac (13121032611739222918981857059768221184153974978685) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cd09f9daef26499
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3848392317319650063601 : Int) * (13121032611739222918981857059768221184153974978685 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-50494881098317808397813329916483099685174802212815046398458622869344685 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH3) = N3.frac (-50494881098317808397813329916483099685174802212815046398458622869344685) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-50494881098317808397813329916483099685174802212815046398458622869344685 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111058890675546623721758675897221450998705611492099919129668897567088322463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH3)) = N3.frac (111058890675546623721758675897221450998705611492099919129668897567088322463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111058890675546623721758675897221450998705611492099919129668897567088322463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111058890675546623721758675897221450998705611492099919129668897567088322463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH3)) = q11EdgeS003G005082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F01AtanDown ^ 2) 2 3 q11EdgeS003G005082F01AtanH3 q11EdgeS003G005082F01AtanH2 q11EdgeS003G005082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54fca79fd5dffe87 : q11EdgeS003G005082F01AtanH1 = N3.frac (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanH1_exact : hsum (-q11EdgeS003G005082F01AtanDown ^ 2) 1 5 = q11EdgeS003G005082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge8 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (-3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F01AtanH1 = N3.frac (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54fca79fd5dffe87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F01AtanH2 = N3.frac (111058890675546623721758675897221450998705611492099919129668897567088322463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff9e811c6e47485b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3848392317319650063601 : Int) * (111058890675546623721758675897221450998705611492099919129668897567088322463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-427398181645816547974001018179061089749131034761901988657064447809888311900419053210682346969263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH2) = N3.frac (-427398181645816547974001018179061089749131034761901988657064447809888311900419053210682346969263) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-427398181645816547974001018179061089749131034761901988657064447809888311900419053210682346969263 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH2)) = N3.frac (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH2)) = q11EdgeS003G005082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F01AtanDown ^ 2) 1 4 q11EdgeS003G005082F01AtanH2 q11EdgeS003G005082F01AtanH1 q11EdgeS003G005082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b4c9255157e1b2e5 : q11EdgeS003G005082F01AtanH0 = N3.frac (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanH0_exact : hsum (-q11EdgeS003G005082F01AtanDown ^ 2) 0 6 = q11EdgeS003G005082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge8 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (-3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F01AtanH0 = N3.frac (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4c9255157e1b2e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F01AtanH1 = N3.frac (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54fca79fd5dffe87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3848392317319650063601 : Int) * (223851240590049742103503278129623910943534843812686638855782304373523182895066838699200336781371217 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-861467394509220037450725587169497259353637989205849520845631176616555846734368065124336920412586895987745718146040772417 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH1) = N3.frac (-861467394509220037450725587169497259353637989205849520845631176616555846734368065124336920412586895987745718146040772417) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-861467394509220037450725587169497259353637989205849520845631176616555846734368065124336920412586895987745718146040772417 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH1)) = N3.frac (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F01AtanDown ^ 2)) * q11EdgeS003G005082F01AtanH1)) = q11EdgeS003G005082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F01AtanDown ^ 2) 0 5 q11EdgeS003G005082F01AtanH1 q11EdgeS003G005082F01AtanH0 q11EdgeS003G005082F01AtanH1_exact hBridge33
theorem q11EdgeS003G005082F01AtanP0_exact : (q11EdgeS003G005082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aeb96645c0482a2d : q11EdgeS003G005082F01AtanP1 = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanP1_exact : (q11EdgeS003G005082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G005082F01AtanP1 = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aeb96645c0482a2d
  have hBridge2 : q11EdgeS003G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge10 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3848392317319650063601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01AtanP0 * (q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3848392317319650063601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3848392317319650063601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F01AtanP0 * (q11EdgeS003G005082F01AtanDown ^ 2)) = q11EdgeS003G005082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01AtanDown ^ 2) 0 q11EdgeS003G005082F01AtanP0 q11EdgeS003G005082F01AtanP1 q11EdgeS003G005082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f20a2e1ebbd4e575 : q11EdgeS003G005082F01AtanP2 = N3.frac (14810123428004906186883475670194123345087201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanP2_exact : (q11EdgeS003G005082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G005082F01AtanP2 = N3.frac (14810123428004906186883475670194123345087201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f20a2e1ebbd4e575
  have hBridge2 : q11EdgeS003G005082F01AtanP1 = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aeb96645c0482a2d
  have hBridge3 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge10 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3848392317319650063601 : Int) * (3848392317319650063601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14810123428004906186883475670194123345087201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01AtanP1 * (q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (14810123428004906186883475670194123345087201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14810123428004906186883475670194123345087201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14810123428004906186883475670194123345087201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F01AtanP1 * (q11EdgeS003G005082F01AtanDown ^ 2)) = q11EdgeS003G005082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01AtanDown ^ 2) 1 q11EdgeS003G005082F01AtanP1 q11EdgeS003G005082F01AtanP2 q11EdgeS003G005082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf7f4f0908e8b4ef : q11EdgeS003G005082F01AtanP3 = N3.frac (56995165218889840503608562350608831569737411650708279670541070801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanP3_exact : (q11EdgeS003G005082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G005082F01AtanP3 = N3.frac (56995165218889840503608562350608831569737411650708279670541070801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf7f4f0908e8b4ef
  have hBridge2 : q11EdgeS003G005082F01AtanP2 = N3.frac (14810123428004906186883475670194123345087201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f20a2e1ebbd4e575
  have hBridge3 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge10 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14810123428004906186883475670194123345087201 : Int) * (3848392317319650063601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (56995165218889840503608562350608831569737411650708279670541070801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01AtanP2 * (q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (56995165218889840503608562350608831569737411650708279670541070801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56995165218889840503608562350608831569737411650708279670541070801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (56995165218889840503608562350608831569737411650708279670541070801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F01AtanP2 * (q11EdgeS003G005082F01AtanDown ^ 2)) = q11EdgeS003G005082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01AtanDown ^ 2) 2 q11EdgeS003G005082F01AtanP2 q11EdgeS003G005082F01AtanP3 q11EdgeS003G005082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0a00594367aa253 : q11EdgeS003G005082F01AtanP4 = N3.frac (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanP4_exact : (q11EdgeS003G005082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G005082F01AtanP4 = N3.frac (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0a00594367aa253
  have hBridge2 : q11EdgeS003G005082F01AtanP3 = N3.frac (56995165218889840503608562350608831569737411650708279670541070801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf7f4f0908e8b4ef
  have hBridge3 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge10 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56995165218889840503608562350608831569737411650708279670541070801 : Int) * (3848392317319650063601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01AtanP3 * (q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F01AtanP3 * (q11EdgeS003G005082F01AtanDown ^ 2)) = q11EdgeS003G005082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01AtanDown ^ 2) 3 q11EdgeS003G005082F01AtanP3 q11EdgeS003G005082F01AtanP4 q11EdgeS003G005082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a61b359ca3899b2 : q11EdgeS003G005082F01AtanP5 = N3.frac (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanP5_exact : (q11EdgeS003G005082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G005082F01AtanP5 = N3.frac (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a61b359ca3899b2
  have hBridge2 : q11EdgeS003G005082F01AtanP4 = N3.frac (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0a00594367aa253
  have hBridge3 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge10 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219339755952739793650610242729089710510704791776390891393415568096907184524622294014401 : Int) * (3848392317319650063601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01AtanP4 * (q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F01AtanP4 * (q11EdgeS003G005082F01AtanDown ^ 2)) = q11EdgeS003G005082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01AtanDown ^ 2) 4 q11EdgeS003G005082F01AtanP4 q11EdgeS003G005082F01AtanP5 q11EdgeS003G005082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d8929606faea1b5 : q11EdgeS003G005082F01AtanP6 = N3.frac (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanP6_exact : (q11EdgeS003G005082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G005082F01AtanP6 = N3.frac (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d8929606faea1b5
  have hBridge2 : q11EdgeS003G005082F01AtanP5 = N3.frac (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a61b359ca3899b2
  have hBridge3 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62035411801 : Int) * (62035411801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3848392317319650063601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F01AtanDown ^ 2) = (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanDown) := pow_two q11EdgeS003G005082F01AtanDown
  have hBridge10 : (q11EdgeS003G005082F01AtanDown ^ 2) = N3.frac (3848392317319650063601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (844105431691290803925694933870755134393966040704928953309860706856470290241457661676625254989322801259918001 : Int) * (3848392317319650063601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F01AtanP5 * (q11EdgeS003G005082F01AtanDown ^ 2)) = N3.frac (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F01AtanP5 * (q11EdgeS003G005082F01AtanDown ^ 2)) = q11EdgeS003G005082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F01AtanDown ^ 2) 5 q11EdgeS003G005082F01AtanP5 q11EdgeS003G005082F01AtanP6 q11EdgeS003G005082F01AtanP5_exact hBridge19
def q11EdgeS003G005082F01AtanSeries : QI := ⟨((792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Rat) / (4095 * 2 ^ 520)), ((792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G005082F01AtanShifted : QI := ⟨((792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Rat) / (4095 * 2 ^ 520)), ((792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G005082F01AtanPositive : QI := ⟨((406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937 : Rat) / (78105926513671875 * 2 ^ 520)), ((406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS003G005082F01AtanValue : QI := ⟨((1665139115031 : Rat) / 1099511627776), ((1665139115033 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_47c030a33ba24c35 : q11EdgeS003G005082F01AtanSeries.lo = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50022dbbaf33d8eb : q11EdgeS003G005082F01AtanSeries.hi = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanSeries_exact : atser q11EdgeS003G005082F01AtanRatio = q11EdgeS003G005082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082F01AtanRatio q11EdgeS003G005082F01AtanDown q11EdgeS003G005082F01AtanUp q11EdgeS003G005082F01AtanH0 q11EdgeS003G005082F01AtanP6 q11EdgeS003G005082F01AtanSeries
    q11EdgeS003G005082F01AtanDown_exact q11EdgeS003G005082F01AtanUp_exact q11EdgeS003G005082F01AtanH0_exact q11EdgeS003G005082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F01AtanDown = N3.frac (62035411801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082F01AtanUp = N3.frac (31017705901) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G005082F01AtanH0 = N3.frac (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4c9255157e1b2e5
  have hBridge7 : q11EdgeS003G005082F01AtanP6 = N3.frac (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d8929606faea1b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62035411801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62035411801 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (62035411801 : Int) * (812547244202866985704163813593779243154503686751999557020812066133687445088570608243213949362830830006321753453269419641023 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (50406702901892563442985382136652697080975746475433000679955657250032946574693052600832822512470772102540797408777962257231139397912423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanH0) = N3.frac (50406702901892563442985382136652697080975746475433000679955657250032946574693052600832822512470772102540797408777962257231139397912423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62035411801 : Int) * (3248448858328550200566468488866671936279951730030686395450484359406312821111107285131158840990957788453966231097050588951694781601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (201518862640899920247442016179134177351496837592856008908459130140680303736653586808202562997215945324150038277853465282147966673480793073401 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanP6) = N3.frac (201518862640899920247442016179134177351496837592856008908459130140680303736653586808202562997215945324150038277853465282147966673480793073401) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (201518862640899920247442016179134177351496837592856008908459130140680303736653586808202562997215945324150038277853465282147966673480793073401 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (201518862640899920247442016179134177351496837592856008908459130140680303736653586808202562997215945324150038277853465282147966673480793073401 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanP6) / (13 : Rat)) = N3.frac (201518862640899920247442016179134177351496837592856008908459130140680303736653586808202562997215945324150038277853465282147966673480793073401) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((50406702901892563442985382136652697080975746475433000679955657250032946574693052600832822512470772102540797408777962257231139397912423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (201518862640899920247442016179134177351496837592856008908459130140680303736653586808202562997215945324150038277853465282147966673480793073401 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanH0) - ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanP6) / (13 : Rat))) = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((50406702901892563442985382136652697080975746475433000679955657250032946574693052600832822512470772102540797408777962257231139397912423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (201518862640899920247442016179134177351496837592856008908459130140680303736653586808202562997215945324150038277853465282147966673480793073401 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (792193540056640526967854280386996287709847791694912973560953217633348049041930516394687199490439917835816705623397359098178290572441702261095133734204286039139 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanH0) + ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanP6) / (13 : Rat))) = N3.frac (792193540056640526967854280386996287709847791694912973560953217633348049041930516394687199490439917835816705623397359098178290572441702261095133734204286039139) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31017705901 : Int) * 1099511627776 - (62035411801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G005082F01AtanUp - q11EdgeS003G005082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((792193540056640526967854280386996287709847791694912973560953217633348049041930516394687199490439917835816705623397359098178290572441702261095133734204286039139 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanH0) + ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F01AtanUp - q11EdgeS003G005082F01AtanDown)) = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082F01AtanSeries.lo = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47c030a33ba24c35
  have hBridge52 : q11EdgeS003G005082F01AtanSeries.hi = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50022dbbaf33d8eb
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanH0) - ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanP6) / (13 : Rat))) = q11EdgeS003G005082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanH0) + ((q11EdgeS003G005082F01AtanDown * q11EdgeS003G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F01AtanUp - q11EdgeS003G005082F01AtanDown)) = q11EdgeS003G005082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85f20200a5c7fbb9 : q11EdgeS003G005082F01AtanShifted.lo = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db22a9b9679cf5a5 : q11EdgeS003G005082F01AtanShifted.hi = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanShifted_exact : atanS q11EdgeS003G005082F01AtanReduced = q11EdgeS003G005082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082F01AtanReduced q11EdgeS003G005082F01AtanRatio q11EdgeS003G005082F01AtanIndex q11EdgeS003G005082F01AtanSeries q11EdgeS003G005082F01AtanShifted
    q11EdgeS003G005082F01AtanIndex_exact q11EdgeS003G005082F01AtanRatio_exact q11EdgeS003G005082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F01AtanSeries.lo = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47c030a33ba24c35
  have hBridge5 : q11EdgeS003G005082F01AtanSeries.hi = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50022dbbaf33d8eb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082F01AtanSeries.lo) = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082F01AtanSeries.hi) = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082F01AtanShifted.lo = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85f20200a5c7fbb9
  have hBridge17 : q11EdgeS003G005082F01AtanShifted.hi = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db22a9b9679cf5a5
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082F01AtanSeries.lo) = q11EdgeS003G005082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082F01AtanSeries.hi) = q11EdgeS003G005082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cf551a24721a2954 : q11EdgeS003G005082F01AtanPositive.lo = N3.frac (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e0169cc7c4263b6 : q11EdgeS003G005082F01AtanPositive.hi = N3.frac (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F01AtanPositive_exact : atanP q11EdgeS003G005082F01AtanMagnitude = q11EdgeS003G005082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082F01AtanMagnitude q11EdgeS003G005082F01AtanReduced q11EdgeS003G005082F01AtanShifted q11EdgeS003G005082F01AtanPositive
    q11EdgeS003G005082F01AtanReduced_exact q11EdgeS003G005082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F01AtanMagnitude = N3.frac (195949209355805172989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (1 : Int) * 11055626505000000000 < (195949209355805172989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184893582850805172988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082F01AtanShifted.lo = N3.frac (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85f20200a5c7fbb9
  have hBridge24 : q11EdgeS003G005082F01AtanShifted.hi = N3.frac (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db22a9b9679cf5a5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (792193540069424087281398268574503928365850807716953482955166274496116296791596413665154139704832571327861705245296850381120450693198561721501819262533544309859 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F01AtanShifted.hi) = N3.frac (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (792193540056640400010970816620046531821377598840381242117945534134062436712678527766095845398680228668202017377351804883654175524758574507876129441304649796509 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F01AtanShifted.lo) = N3.frac (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082F01AtanPositive.lo = N3.frac (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf551a24721a2954
  have hBridge46 : q11EdgeS003G005082F01AtanPositive.hi = N3.frac (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e0169cc7c4263b6
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F01AtanShifted.hi) = q11EdgeS003G005082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F01AtanShifted.lo) = q11EdgeS003G005082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082F01AtanValue_exact : atanI q11EdgeS003G005082F01AtanArgument = q11EdgeS003G005082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082F01AtanArgument q11EdgeS003G005082F01AtanMagnitude q11EdgeS003G005082F01AtanPositive q11EdgeS003G005082F01AtanValue
    q11EdgeS003G005082F01AtanMagnitude_exact q11EdgeS003G005082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F01AtanArgument = N3.frac (195949209355805172989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (0 : Int) * 11055626505000000000 ≤ (195949209355805172989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195949209355805172989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F01AtanPositive.lo = N3.frac (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf551a24721a2954
  have hBridge10 : q11EdgeS003G005082F01AtanPositive.hi = N3.frac (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e0169cc7c4263b6
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1665139115031 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33806502298490524411263139472683254281455553418314096995532676900122311105240884895300219559594295954700353711555504395479772052216959457781661499190734283646613522703450112 rfl
  have hInt13 : (406005979679902294034676941204082033524440436862821318732401350871473455924911874685357736007344354300270874088074047277711833850988658970571816940610387020620067651801624937 : Int) * 1099511627776 < ((1665139115031 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234284188488203494742817096697497116285087430152612909263148886146951046820301961149639601001897254515957265718491665420175121258891054233285944910379160116353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS003G005082F01AtanPositive.lo) = N3.frac (1665139115031) 1099511627776 := root129_rdn_cert (1665139115031 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1665139115033 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33809166251155381561476419091586088252052506975691367610178770579084501257155030485699802448526811568044259634846363923808884633767400326192173532349821456898041201645584383 rfl
  have hInt17 : (406005979680146123520392918262493527083354629411709868611456690384246415618965404530833319897232847771288032447395959785799876036892404097253730815682408383961994734142443159 : Int) * 1099511627776 ≤ (1665139115033 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234281524535538637592603817078594282314490476595235638648502792467988856668387815559240018112964738902613359795200805891846008677340613364875432877220072943101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS003G005082F01AtanPositive.hi) = N3.frac (1665139115033) 1099511627776 := root129_rup_cert (1665139115033 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082F01AtanValue.lo = N3.frac (1665139115031) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082F01AtanValue.hi = N3.frac (1665139115033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665139115031 : Int) * 1099511627776 = (1665139115031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082F01AtanPositive.lo) = q11EdgeS003G005082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665139115033 : Int) * 1099511627776 = (1665139115033 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082F01AtanPositive.hi) = q11EdgeS003G005082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082F01 : EV := ⟨⟨((1893749509723 : Rat) / 1099511627776), ((1893749509729 : Rat) / 1099511627776)⟩, ⟨((2986585410659 : Rat) / 2199023255552), ((2986585410661 : Rat) / 2199023255552)⟩, ⟨((1665139115031 : Rat) / 1099511627776), ((1665139115033 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082F01AtU_exact : edge q11EdgeS003G005082F01U q11EdgeS003G005082Y = q11EdgeS003G005082F01 := by
  refine q11Edge082_exact q11EdgeS003G005082F01U q11EdgeS003G005082Y q11EdgeS003G005082F01LogArgument q11EdgeS003G005082F01AtanArgument q11EdgeS003G005082F01LogValue q11EdgeS003G005082F01AtanValue q11EdgeS003G005082F01
    q11EdgeS003G005082F01LogArgument_exact q11EdgeS003G005082F01AtanArgument_exact q11EdgeS003G005082F01LogValue_exact q11EdgeS003G005082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F01U = N3.frac (195949209355805172989) (50466150063568805000) := rfl
  have hBridge5 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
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
  have hInt17 : 0 < (50466150063568805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50466150063568804999 rfl
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (195949209355805172989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195949209355805172989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082F01LogValue.lo = N3.frac (2986585410659) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G005082F01LogValue.hi = N3.frac (2986585410661) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2986585410659 : Int) * (2199023255552 : Int) = (2986585410659 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.lo) = N3.frac (2986585410659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2986585410661 : Int) * (2199023255552 : Int) = (2986585410661 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.hi) = N3.frac (2986585410661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082F01AtanValue.lo = N3.frac (1665139115031) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082F01AtanValue.hi = N3.frac (1665139115033) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2986585410659 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787562155107 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.lo) - (1 : Rat)) = N3.frac (787562155107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (195949209355805172989 : Int) * (787562155107 : Int) * (110976237607964845322650255360000 : Int) = (154322181611770649200435784804823 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.lo) - (1 : Rat))) = N3.frac (154322181611770649200435784804823) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1665139115031 : Int) * (173400371262445070816641024 : Int) = (57528612920778023427046875 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.lo) = N3.frac (57528612920778023427046875) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((154322181611770649200435784804823 : Int) * 173400371262445070816641024 + (57528612920778023427046875 : Int) * 110976237607964845322650255360000) * (110976237607964845322650255360000 : Int) = (191140493881068584193745784804823 : Int) * 110976237607964845322650255360000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.lo)) = N3.frac (191140493881068584193745784804823) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2986585410661 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787562155109 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.hi) - (1 : Rat)) = N3.frac (787562155109) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (195949209355805172989 : Int) * (787562155109 : Int) * (110976237607964845322650255360000 : Int) = (154322181612162547619147395150801 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.hi) - (1 : Rat))) = N3.frac (154322181612162547619147395150801) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1665139115033 : Int) * (173400371262445070816641024 : Int) = (57528612920847121092703125 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.hi) = N3.frac (57528612920847121092703125) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((154322181612162547619147395150801 : Int) * 173400371262445070816641024 + (57528612920847121092703125 : Int) * 110976237607964845322650255360000) * (110976237607964845322650255360000 : Int) = (191140493881504705118477395150801 : Int) * 110976237607964845322650255360000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.hi)) = N3.frac (191140493881504705118477395150801) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110976237607964845322650255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1893749509723 : Int) * 110976237607964845322650255360000 ≤ (191140493881068584193745784804823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95706647572681574488790320283648 rfl
  have hInt80 : (191140493881068584193745784804823 : Int) * 1099511627776 < ((1893749509723 : Int)+1) * 110976237607964845322650255360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15269590035283270833859935076351 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.lo))) = N3.frac (1893749509723) 1099511627776 := root129_rdn_cert (1893749509723 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110976237607964845322650255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1893749509729 : Int)-1) * 110976237607964845322650255360000 < (191140493881504705118477395150801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20345487391684615303572358168575 rfl
  have hInt84 : (191140493881504705118477395150801 : Int) * 1099511627776 ≤ (1893749509729 : Int) * 110976237607964845322650255360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90630750216280230019077897191424 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.hi))) = N3.frac (1893749509729) 1099511627776 := root129_rup_cert (1893749509729 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082F01.g.lo = N3.frac (1893749509723) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1893749509723 : Int) * 1099511627776 = (1893749509723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.lo))) = q11EdgeS003G005082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082F01.g.hi = N3.frac (1893749509729) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1893749509729 : Int) * 1099511627776 = (1893749509729 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F01AtanValue.hi))) = q11EdgeS003G005082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082F01.l.lo = N3.frac (2986585410659) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2986585410659 : Int) * 2199023255552 = (2986585410659 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.lo) = q11EdgeS003G005082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082F01.l.hi = N3.frac (2986585410661) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2986585410661 : Int) * 2199023255552 = (2986585410661 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F01LogValue.hi) = q11EdgeS003G005082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082F01.a.lo = N3.frac (1665139115031) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1665139115031 : Int) * 1099511627776 = (1665139115031 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082F01AtanValue.lo = q11EdgeS003G005082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082F01.a.hi = N3.frac (1665139115033) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1665139115033 : Int) * 1099511627776 = (1665139115033 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082F01AtanValue.hi = q11EdgeS003G005082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082F01_exact : edge (q11EdgeS003G005082X + frequencyEdge 1) q11EdgeS003G005082Y = q11EdgeS003G005082F01 := by
  rw [q11EdgeS003G005082F01U_exact]
  exact q11EdgeS003G005082F01AtU_exact

end Li2Lean.P0.Q11Data
end
