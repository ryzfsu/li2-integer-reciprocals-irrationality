/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082F01U : Rat := ((19552911789573000089029 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082F01LogArgument : Rat := ((382722580801021997705477196427789241926162841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082F01AtanArgument : Rat := ((19552911789573000089029 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082F01U_exact : q11EdgeS001G032082X + frequencyEdge 1 = q11EdgeS001G032082F01U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 2 + (3 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (19552911789573000089029 : Int) * 5015492509685138605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G032082X + frequencyEdge 1) = N3.frac (19552911789573000089029) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082F01U = N3.frac (19552911789573000089029) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19552911789573000089029 : Int) * 5015492509685138605000 = (19552911789573000089029 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X + frequencyEdge 1) = q11EdgeS001G032082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082F01LogArgument_exact : q11EdgeS001G032082F01U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082F01LogArgument := by
  have hBridge1 : q11EdgeS001G032082F01U = N3.frac (19552911789573000089029) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19552911789573000089029 : Int) * (19552911789573000089029 : Int) * (25155165114707730163477834798061346025000000 : Int) = (382316359450822820913074696427789241926162841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082F01U * q11EdgeS001G032082F01U) = N3.frac (382316359450822820913074696427789241926162841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01U ^ 2) = (q11EdgeS001G032082F01U * q11EdgeS001G032082F01U) := pow_two q11EdgeS001G032082F01U
  have hBridge8 : (q11EdgeS001G032082F01U ^ 2) = N3.frac (382316359450822820913074696427789241926162841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((382316359450822820913074696427789241926162841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (382722580801021997705477196427789241926162841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082F01U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (382722580801021997705477196427789241926162841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082F01LogArgument = N3.frac (382722580801021997705477196427789241926162841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382722580801021997705477196427789241926162841 : Int) * 25155165114707730163477834798061346025000000 = (382722580801021997705477196427789241926162841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082F01U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082F01AtanArgument_exact : q11EdgeS001G032082F01U / q11EdgeS001G032082Y = q11EdgeS001G032082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G032082F01U = N3.frac (19552911789573000089029) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19552911789573000089029 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (19552911789573000089029 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082F01U / q11EdgeS001G032082Y) = N3.frac (19552911789573000089029) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082F01AtanArgument = N3.frac (19552911789573000089029) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19552911789573000089029 : Int) * 637354964050000000000 = (19552911789573000089029 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082F01U / q11EdgeS001G032082Y) = q11EdgeS001G032082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082F01LogK : Int := 4
def q11EdgeS001G032082F01LogDown : Rat := ((1045530624337 : Rat) / 1099511627776)
def q11EdgeS001G032082F01LogUp : Rat := ((522765312169 : Rat) / 549755813888)
def q11EdgeS001G032082F01LogY : Rat := ((-53981003439 : Rat) / 2145042252113)
theorem q11EdgeS001G032082F01LogK_exact : logRed q11EdgeS001G032082F01LogArgument = q11EdgeS001G032082F01LogK := by
  have hBridge1 : q11EdgeS001G032082F01LogArgument = N3.frac (382722580801021997705477196427789241926162841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10214776659585994413241917861492145901641239 : Int) * 382722580801021997705477196427789241926162841 + (155412443831546549132263316404922679667325659 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082F01LogArgument.num = (382722580801021997705477196427789241926162841 : Int) ∧ q11EdgeS001G032082F01LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (-10214776659585994413241917861492145901641239) (155412443831546549132263316404922679667325659) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382722580801021997705477196427789241926162841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382722580801021997705477196427789241926162841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382722580801021997705477196427789241926162841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402482641835323682615645356768981536400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382722580801021997705477196427789241926162841 : Int) * 1 * (402482641835323682615645356768981536400000000 : Int) = (382722580801021997705477196427789241926162841 : Int) * 25155165114707730163477834798061346025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082F01LogArgument / pow2z (4 : Int)) = N3.frac (382722580801021997705477196427789241926162841) (402482641835323682615645356768981536400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (402482641835323682615645356768981536400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402482641835323682615645356768981536399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382722580801021997705477196427789241926162841 : Int) * 3 ≤ (4 : Int) * 402482641835323682615645356768981536400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461762824938228737346149837792558419821511477 rfl
  have hBridge42 : (q11EdgeS001G032082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (402482641835323682615645356768981536400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402482641835323682615645356768981536399999999 rfl
  have hInt45 : (2 : Int) * 402482641835323682615645356768981536400000000 ≤ (382722580801021997705477196427789241926162841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343202458732418627885140875745404652978488523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G032082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382722580801021997705477196427789241926162841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G032082F01LogDown_exact : rdn (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK) = q11EdgeS001G032082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogArgument = N3.frac (382722580801021997705477196427789241926162841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402482641835323682615645356768981536400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382722580801021997705477196427789241926162841 : Int) * 1 * (402482641835323682615645356768981536400000000 : Int) = (382722580801021997705477196427789241926162841 : Int) * 25155165114707730163477834798061346025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK) = N3.frac (382722580801021997705477196427789241926162841) (402482641835323682615645356768981536400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402482641835323682615645356768981536400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045530624337 : Int) * 402482641835323682615645356768981536400000000 ≤ (382722580801021997705477196427789241926162841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272257235914846208319067003378879542754671616 rfl
  have hInt18 : (382722580801021997705477196427789241926162841 : Int) * 1099511627776 < ((1045530624337 : Int)+1) * 402482641835323682615645356768981536400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130225405920477474296578353390101993645328383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK)) = N3.frac (1045530624337) 1099511627776 := root129_rdn_cert (1045530624337 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F01LogDown = N3.frac (1045530624337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045530624337 : Int) * 1099511627776 = (1045530624337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK)) = q11EdgeS001G032082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F01LogUp_exact : rup (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK) = q11EdgeS001G032082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogArgument = N3.frac (382722580801021997705477196427789241926162841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402482641835323682615645356768981536400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382722580801021997705477196427789241926162841 : Int) * 1 * (402482641835323682615645356768981536400000000 : Int) = (382722580801021997705477196427789241926162841 : Int) * 25155165114707730163477834798061346025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK) = N3.frac (382722580801021997705477196427789241926162841) (402482641835323682615645356768981536400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402482641835323682615645356768981536400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045530624338 : Int)-1) * 402482641835323682615645356768981536400000000 < (382722580801021997705477196427789241926162841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272257235914846208319067003378879542754671615 rfl
  have hInt18 : (382722580801021997705477196427789241926162841 : Int) * 1099511627776 ≤ (1045530624338 : Int) * 402482641835323682615645356768981536400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130225405920477474296578353390101993645328384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK)) = N3.frac (1045530624338) 1099511627776 := root129_rup_cert (1045530624338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F01LogUp = N3.frac (522765312169) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045530624338 : Int) * 549755813888 = (522765312169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082F01LogArgument / pow2z q11EdgeS001G032082F01LogK)) = q11EdgeS001G032082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F01LogY_exact : logCoordinate q11EdgeS001G032082F01LogDown = q11EdgeS001G032082F01LogY := by
  have hBridge1 : q11EdgeS001G032082F01LogDown = N3.frac (1045530624337) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1045530624337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53981003439 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082F01LogDown - (1 : Rat)) = N3.frac (-53981003439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1045530624337 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145042252113 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082F01LogDown + (1 : Rat)) = N3.frac (2145042252113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53981003439 : Int) * 1099511627776 * (2145042252113 : Int) = (-53981003439 : Int) * 1099511627776 * (2145042252113 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082F01LogDown - (1 : Rat)) / (q11EdgeS001G032082F01LogDown + (1 : Rat))) = N3.frac (-53981003439) (2145042252113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082F01LogDown = ((q11EdgeS001G032082F01LogDown - (1 : Rat)) / (q11EdgeS001G032082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082F01LogDown = N3.frac (-53981003439) (2145042252113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt23 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53981003439 : Int) * 2145042252113 = (-53981003439 : Int) * 2145042252113 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082F01LogDown = q11EdgeS001G032082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082F01LogH0 : Rat := ((72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068 : Rat) / 72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715)
def q11EdgeS001G032082F01LogH1 : Rat := ((15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179 : Rat) / 47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705)
def q11EdgeS001G032082F01LogH2 : Rat := ((682196765255830145821351203941755506519693380371358341631590318176006784288 : Rat) / 3409440778771909734608252349985975124414665345122265124560513314425056901315)
def q11EdgeS001G032082F01LogH3 : Rat := ((21181532676217579734227560805202281245198043643205 : Rat) / 148197693545239598870147631936458002311293286563527)
def q11EdgeS001G032082F01LogH4 : Rat := ((4603590403221877595550268 : Rat) / 41410856370150099476682921)
def q11EdgeS001G032082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F01LogP1 : Rat := ((2913948732281329826721 : Rat) / 4601206263350011052964769)
def q11EdgeS001G032082F01LogP2 : Rat := ((8491097214363969207774021806946867885611841 : Rat) / 21171099077891371267163947419494000330184755223361)
def q11EdgeS001G032082F01LogP3 : Rat := ((24742621963473419167468336636342019667723782782448470877595803361 : Rat) / 97412593679197420988807209999599289268990438432064717844586094697858768609)
def q11EdgeS001G032082F01LogP4 : Rat := ((72098731903779557648356040997291240555238974549571059375786089964412730412626919409281 : Rat) / 448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321)
def q11EdgeS001G032082F01LogP5 : Rat := ((210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601 : Rat) / 2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849)
def q11EdgeS001G032082F01LogP6 : Rat := ((612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321 : Rat) / 9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881)
theorem q11EdgeS001G032082F01LogH6_exact : hsum (q11EdgeS001G032082F01LogY ^ 2) 6 0 = q11EdgeS001G032082F01LogH6 := by
  have hBridge1 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt2 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge6 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge8 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082F01LogH5_exact : hsum (q11EdgeS001G032082F01LogY ^ 2) 5 1 = q11EdgeS001G032082F01LogH5 := by
  have hBridge1 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt2 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge6 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge8 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2913948732281329826721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4601206263350011052964769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH6)) = q11EdgeS001G032082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 5 0 q11EdgeS001G032082F01LogH6 q11EdgeS001G032082F01LogH5 q11EdgeS001G032082F01LogH6_exact hBridge32
theorem q11EdgeS001G032082F01LogH4_exact : hsum (q11EdgeS001G032082F01LogY ^ 2) 4 2 = q11EdgeS001G032082F01LogH4 := by
  have hBridge1 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt2 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge6 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge8 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogH4 = N3.frac (4603590403221877595550268) (41410856370150099476682921) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2913948732281329826721 : Int) * (1 : Int) * (4601206263350011052964769 : Int) = (264904430207393620611 : Int) * 4601206263350011052964769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH5) = N3.frac (264904430207393620611) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41410856370150099476682921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4601206263350011052964769 + (264904430207393620611 : Int) * 9) * (41410856370150099476682921 : Int) = (4603590403221877595550268 : Int) * 9 * 4601206263350011052964769 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH5)) = N3.frac (4603590403221877595550268) (41410856370150099476682921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41410856370150099476682921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41410856370150099476682921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4603590403221877595550268 : Int) * 41410856370150099476682921 = (4603590403221877595550268 : Int) * 41410856370150099476682921 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH5)) = q11EdgeS001G032082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 4 1 q11EdgeS001G032082F01LogH5 q11EdgeS001G032082F01LogH4 q11EdgeS001G032082F01LogH5_exact hBridge32
theorem q11EdgeS001G032082F01LogH3_exact : hsum (q11EdgeS001G032082F01LogY ^ 2) 3 3 = q11EdgeS001G032082F01LogH3 := by
  have hBridge1 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt2 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge6 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge8 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogH3 = N3.frac (21181532676217579734227560805202281245198043643205) (148197693545239598870147631936458002311293286563527) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F01LogH4 = N3.frac (4603590403221877595550268) (41410856370150099476682921) := rfl
  have hInt19 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41410856370150099476682921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21171099077891371267163947419494000330184755223361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2913948732281329826721 : Int) * (4603590403221877595550268 : Int) * (21171099077891371267163947419494000330184755223361 : Int) = (1490514046601209580516197958325845001898345692 : Int) * 4601206263350011052964769 * 41410856370150099476682921 := rfl
  have hBridge23 : ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH4) = N3.frac (1490514046601209580516197958325845001898345692) (21171099077891371267163947419494000330184755223361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21171099077891371267163947419494000330184755223361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148197693545239598870147631936458002311293286563527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21171099077891371267163947419494000330184755223361 + (1490514046601209580516197958325845001898345692 : Int) * 7) * (148197693545239598870147631936458002311293286563527 : Int) = (21181532676217579734227560805202281245198043643205 : Int) * 7 * 21171099077891371267163947419494000330184755223361 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH4)) = N3.frac (21181532676217579734227560805202281245198043643205) (148197693545239598870147631936458002311293286563527) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148197693545239598870147631936458002311293286563527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148197693545239598870147631936458002311293286563527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21181532676217579734227560805202281245198043643205 : Int) * 148197693545239598870147631936458002311293286563527 = (21181532676217579734227560805202281245198043643205 : Int) * 148197693545239598870147631936458002311293286563527 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH4)) = q11EdgeS001G032082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 3 2 q11EdgeS001G032082F01LogH4 q11EdgeS001G032082F01LogH3 q11EdgeS001G032082F01LogH4_exact hBridge32
theorem q11EdgeS001G032082F01LogH2_exact : hsum (q11EdgeS001G032082F01LogY ^ 2) 2 4 = q11EdgeS001G032082F01LogH2 := by
  have hBridge1 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt2 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge6 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge8 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogH2 = N3.frac (682196765255830145821351203941755506519693380371358341631590318176006784288) (3409440778771909734608252349985975124414665345122265124560513314425056901315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F01LogH3 = N3.frac (21181532676217579734227560805202281245198043643205) (148197693545239598870147631936458002311293286563527) := rfl
  have hInt19 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148197693545239598870147631936458002311293286563527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (681888155754381946921650469997195024882933069024453024912102662885011380263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2913948732281329826721 : Int) * (21181532676217579734227560805202281245198043643205 : Int) * (681888155754381946921650469997195024882933069024453024912102662885011380263 : Int) = (61721900289639779940146788912096327352062269381063343897531058199080805 : Int) * 4601206263350011052964769 * 148197693545239598870147631936458002311293286563527 := rfl
  have hBridge23 : ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH3) = N3.frac (61721900289639779940146788912096327352062269381063343897531058199080805) (681888155754381946921650469997195024882933069024453024912102662885011380263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681888155754381946921650469997195024882933069024453024912102662885011380263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3409440778771909734608252349985975124414665345122265124560513314425056901315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 681888155754381946921650469997195024882933069024453024912102662885011380263 + (61721900289639779940146788912096327352062269381063343897531058199080805 : Int) * 5) * (3409440778771909734608252349985975124414665345122265124560513314425056901315 : Int) = (682196765255830145821351203941755506519693380371358341631590318176006784288 : Int) * 5 * 681888155754381946921650469997195024882933069024453024912102662885011380263 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH3)) = N3.frac (682196765255830145821351203941755506519693380371358341631590318176006784288) (3409440778771909734608252349985975124414665345122265124560513314425056901315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3409440778771909734608252349985975124414665345122265124560513314425056901315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3409440778771909734608252349985975124414665345122265124560513314425056901315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682196765255830145821351203941755506519693380371358341631590318176006784288 : Int) * 3409440778771909734608252349985975124414665345122265124560513314425056901315 = (682196765255830145821351203941755506519693380371358341631590318176006784288 : Int) * 3409440778771909734608252349985975124414665345122265124560513314425056901315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH3)) = q11EdgeS001G032082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 2 3 q11EdgeS001G032082F01LogH3 q11EdgeS001G032082F01LogH2 q11EdgeS001G032082F01LogH3_exact hBridge32
theorem q11EdgeS001G032082F01LogH1_exact : hsum (q11EdgeS001G032082F01LogY ^ 2) 1 5 = q11EdgeS001G032082F01LogH1 := by
  have hBridge1 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt2 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge6 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge8 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogH1 = N3.frac (15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179) (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F01LogH2 = N3.frac (682196765255830145821351203941755506519693380371358341631590318176006784288) (3409440778771909734608252349985975124414665345122265124560513314425056901315) := rfl
  have hInt19 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3409440778771909734608252349985975124414665345122265124560513314425056901315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15687540265806250476349136729194208500267294745011449928354908340046058963260993746878671055004771235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2913948732281329826721 : Int) * (682196765255830145821351203941755506519693380371358341631590318176006784288 : Int) * (15687540265806250476349136729194208500267294745011449928354908340046058963260993746878671055004771235 : Int) = (1987886399283650206782550847411680756504097067587646253188920403675064746531532368219463465359648 : Int) * 4601206263350011052964769 * 3409440778771909734608252349985975124414665345122265124560513314425056901315 := rfl
  have hBridge23 : ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH2) = N3.frac (1987886399283650206782550847411680756504097067587646253188920403675064746531532368219463465359648) (15687540265806250476349136729194208500267294745011449928354908340046058963260993746878671055004771235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15687540265806250476349136729194208500267294745011449928354908340046058963260993746878671055004771235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15687540265806250476349136729194208500267294745011449928354908340046058963260993746878671055004771235 + (1987886399283650206782550847411680756504097067587646253188920403675064746531532368219463465359648 : Int) * 3) * (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 : Int) = (15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179 : Int) * 3 * 15687540265806250476349136729194208500267294745011449928354908340046058963260993746878671055004771235 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH2)) = N3.frac (15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179) (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179 : Int) * 47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 = (15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179 : Int) * 47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH2)) = q11EdgeS001G032082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 1 4 q11EdgeS001G032082F01LogH2 q11EdgeS001G032082F01LogH1 q11EdgeS001G032082F01LogH2_exact hBridge32
theorem q11EdgeS001G032082F01LogH0_exact : hsum (q11EdgeS001G032082F01LogY ^ 2) 0 6 = q11EdgeS001G032082F01LogH0 := by
  have hBridge1 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt2 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge6 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge8 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F01LogH0 = N3.frac (72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068) (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F01LogH1 = N3.frac (15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179) (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705) := rfl
  have hInt19 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2913948732281329826721 : Int) * (15693503925004101426969484381736443542536807036214212867114475101257084157500588343983329445400850179 : Int) * (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) = (15243355289105925062594618950172782498744448801805920993589689099298791955424550703169185819277484342202100413081383944353 : Int) * 4601206263350011052964769 * 47062620797418751429047410187582625500801884235034349785064725020138176889782981240636013165014313705 := rfl
  have hBridge23 : ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH1) = N3.frac (15243355289105925062594618950172782498744448801805920993589689099298791955424550703169185819277484342202100413081383944353) (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 + (15243355289105925062594618950172782498744448801805920993589689099298791955424550703169185819277484342202100413081383944353 : Int) * 1) * (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) = (72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068 : Int) * 1 * 72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH1)) = N3.frac (72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068) (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068 : Int) * 72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 = (72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068 : Int) * 72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F01LogY ^ 2) * q11EdgeS001G032082F01LogH1)) = q11EdgeS001G032082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 0 5 q11EdgeS001G032082F01LogH1 q11EdgeS001G032082F01LogH0 q11EdgeS001G032082F01LogH1_exact hBridge32
theorem q11EdgeS001G032082F01LogP0_exact : (q11EdgeS001G032082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F01LogP0 := by
  have hBridge1 : q11EdgeS001G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082F01LogP1_exact : (q11EdgeS001G032082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F01LogP1 := by
  have hBridge1 : q11EdgeS001G032082F01LogP1 = N3.frac (2913948732281329826721) (4601206263350011052964769) := rfl
  have hBridge2 : q11EdgeS001G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt4 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge8 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge10 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2913948732281329826721 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 1 * 4601206263350011052964769 := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogP0 * (q11EdgeS001G032082F01LogY ^ 2)) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2913948732281329826721 : Int) * 4601206263350011052964769 = (2913948732281329826721 : Int) * 4601206263350011052964769 := rfl
  have hBridge19 : (q11EdgeS001G032082F01LogP0 * (q11EdgeS001G032082F01LogY ^ 2)) = q11EdgeS001G032082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 0 q11EdgeS001G032082F01LogP0 q11EdgeS001G032082F01LogP1 q11EdgeS001G032082F01LogP0_exact hBridge19
theorem q11EdgeS001G032082F01LogP2_exact : (q11EdgeS001G032082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F01LogP2 := by
  have hBridge1 : q11EdgeS001G032082F01LogP2 = N3.frac (8491097214363969207774021806946867885611841) (21171099077891371267163947419494000330184755223361) := rfl
  have hBridge2 : q11EdgeS001G032082F01LogP1 = N3.frac (2913948732281329826721) (4601206263350011052964769) := rfl
  have hBridge3 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt4 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge8 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge10 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge9.trans hBridge8
  have hInt11 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21171099077891371267163947419494000330184755223361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2913948732281329826721 : Int) * (2913948732281329826721 : Int) * (21171099077891371267163947419494000330184755223361 : Int) = (8491097214363969207774021806946867885611841 : Int) * 4601206263350011052964769 * 4601206263350011052964769 := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogP1 * (q11EdgeS001G032082F01LogY ^ 2)) = N3.frac (8491097214363969207774021806946867885611841) (21171099077891371267163947419494000330184755223361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21171099077891371267163947419494000330184755223361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21171099077891371267163947419494000330184755223361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8491097214363969207774021806946867885611841 : Int) * 21171099077891371267163947419494000330184755223361 = (8491097214363969207774021806946867885611841 : Int) * 21171099077891371267163947419494000330184755223361 := rfl
  have hBridge19 : (q11EdgeS001G032082F01LogP1 * (q11EdgeS001G032082F01LogY ^ 2)) = q11EdgeS001G032082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 1 q11EdgeS001G032082F01LogP1 q11EdgeS001G032082F01LogP2 q11EdgeS001G032082F01LogP1_exact hBridge19
theorem q11EdgeS001G032082F01LogP3_exact : (q11EdgeS001G032082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F01LogP3 := by
  have hBridge1 : q11EdgeS001G032082F01LogP3 = N3.frac (24742621963473419167468336636342019667723782782448470877595803361) (97412593679197420988807209999599289268990438432064717844586094697858768609) := rfl
  have hBridge2 : q11EdgeS001G032082F01LogP2 = N3.frac (8491097214363969207774021806946867885611841) (21171099077891371267163947419494000330184755223361) := rfl
  have hBridge3 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt4 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge8 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge10 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge9.trans hBridge8
  have hInt11 : (21171099077891371267163947419494000330184755223361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97412593679197420988807209999599289268990438432064717844586094697858768609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8491097214363969207774021806946867885611841 : Int) * (2913948732281329826721 : Int) * (97412593679197420988807209999599289268990438432064717844586094697858768609 : Int) = (24742621963473419167468336636342019667723782782448470877595803361 : Int) * 21171099077891371267163947419494000330184755223361 * 4601206263350011052964769 := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogP2 * (q11EdgeS001G032082F01LogY ^ 2)) = N3.frac (24742621963473419167468336636342019667723782782448470877595803361) (97412593679197420988807209999599289268990438432064717844586094697858768609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97412593679197420988807209999599289268990438432064717844586094697858768609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97412593679197420988807209999599289268990438432064717844586094697858768609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24742621963473419167468336636342019667723782782448470877595803361 : Int) * 97412593679197420988807209999599289268990438432064717844586094697858768609 = (24742621963473419167468336636342019667723782782448470877595803361 : Int) * 97412593679197420988807209999599289268990438432064717844586094697858768609 := rfl
  have hBridge19 : (q11EdgeS001G032082F01LogP2 * (q11EdgeS001G032082F01LogY ^ 2)) = q11EdgeS001G032082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 2 q11EdgeS001G032082F01LogP2 q11EdgeS001G032082F01LogP3 q11EdgeS001G032082F01LogP2_exact hBridge19
theorem q11EdgeS001G032082F01LogP4_exact : (q11EdgeS001G032082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F01LogP4 := by
  have hBridge1 : q11EdgeS001G032082F01LogP4 = N3.frac (72098731903779557648356040997291240555238974549571059375786089964412730412626919409281) (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321) := rfl
  have hBridge2 : q11EdgeS001G032082F01LogP3 = N3.frac (24742621963473419167468336636342019667723782782448470877595803361) (97412593679197420988807209999599289268990438432064717844586094697858768609) := rfl
  have hBridge3 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt4 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge8 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge10 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge9.trans hBridge8
  have hInt11 : (97412593679197420988807209999599289268990438432064717844586094697858768609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24742621963473419167468336636342019667723782782448470877595803361 : Int) * (2913948732281329826721 : Int) * (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 : Int) = (72098731903779557648356040997291240555238974549571059375786089964412730412626919409281 : Int) * 97412593679197420988807209999599289268990438432064717844586094697858768609 * 4601206263350011052964769 := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogP3 * (q11EdgeS001G032082F01LogY ^ 2)) = N3.frac (72098731903779557648356040997291240555238974549571059375786089964412730412626919409281) (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72098731903779557648356040997291240555238974549571059375786089964412730412626919409281 : Int) * 448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 = (72098731903779557648356040997291240555238974549571059375786089964412730412626919409281 : Int) * 448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 := rfl
  have hBridge19 : (q11EdgeS001G032082F01LogP3 * (q11EdgeS001G032082F01LogY ^ 2)) = q11EdgeS001G032082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 3 q11EdgeS001G032082F01LogP3 q11EdgeS001G032082F01LogP4 q11EdgeS001G032082F01LogP3_exact hBridge19
theorem q11EdgeS001G032082F01LogP5_exact : (q11EdgeS001G032082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F01LogP5 := by
  have hBridge1 : q11EdgeS001G032082F01LogP5 = N3.frac (210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601) (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849) := rfl
  have hBridge2 : q11EdgeS001G032082F01LogP4 = N3.frac (72098731903779557648356040997291240555238974549571059375786089964412730412626919409281) (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321) := rfl
  have hBridge3 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt4 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge8 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge10 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge9.trans hBridge8
  have hInt11 : (448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72098731903779557648356040997291240555238974549571059375786089964412730412626919409281 : Int) * (2913948732281329826721 : Int) * (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 : Int) = (210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601 : Int) * 448215436165892870752832477976977385721922707000327140810140238287030256093171249910819173000136321 * 4601206263350011052964769 := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogP4 * (q11EdgeS001G032082F01LogY ^ 2)) = N3.frac (210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601) (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601 : Int) * 2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 = (210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601 : Int) * 2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 := rfl
  have hBridge19 : (q11EdgeS001G032082F01LogP4 * (q11EdgeS001G032082F01LogY ^ 2)) = q11EdgeS001G032082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 4 q11EdgeS001G032082F01LogP4 q11EdgeS001G032082F01LogP5 q11EdgeS001G032082F01LogP4_exact hBridge19
theorem q11EdgeS001G032082F01LogP6_exact : (q11EdgeS001G032082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F01LogP6 := by
  have hBridge1 : q11EdgeS001G032082F01LogP6 = N3.frac (612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321) (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881) := rfl
  have hBridge2 : q11EdgeS001G032082F01LogP5 = N3.frac (210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601) (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849) := rfl
  have hBridge3 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hInt4 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge8 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge10 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge9.trans hBridge8
  have hInt11 : (2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210092008430109911770242124946790861114927102581479368150745143514104704023382399105251377049525055409197601 : Int) * (2913948732281329826721 : Int) * (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 : Int) = (612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321 : Int) * 2062331672216663340662469691003309143612905659353929624929926073323703938389025792064139542606901198567737235572788210274849 * 4601206263350011052964769 := rfl
  have hBridge15 : (q11EdgeS001G032082F01LogP5 * (q11EdgeS001G032082F01LogY ^ 2)) = N3.frac (612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321) (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321 : Int) * 9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 = (612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321 : Int) * 9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 := rfl
  have hBridge19 : (q11EdgeS001G032082F01LogP5 * (q11EdgeS001G032082F01LogY ^ 2)) = q11EdgeS001G032082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01LogY ^ 2) 5 q11EdgeS001G032082F01LogP5 q11EdgeS001G032082F01LogP6 q11EdgeS001G032082F01LogP5_exact hBridge19
def q11EdgeS001G032082F01LogPositive : QI := ⟨((2993142391585 : Rat) / 1099511627776), ((2993142391587 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082F01LogPositive_exact : logPos q11EdgeS001G032082F01LogArgument q11EdgeS001G032082F01LogK = q11EdgeS001G032082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082F01LogArgument q11EdgeS001G032082F01LogK q11EdgeS001G032082F01LogDown q11EdgeS001G032082F01LogUp q11EdgeS001G032082F01LogY q11EdgeS001G032082F01LogH0 q11EdgeS001G032082F01LogP6 q11EdgeS001G032082F01LogPositive
    q11EdgeS001G032082F01LogDown_exact q11EdgeS001G032082F01LogUp_exact q11EdgeS001G032082F01LogY_exact q11EdgeS001G032082F01LogH0_exact q11EdgeS001G032082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F01LogDown = N3.frac (1045530624337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082F01LogUp = N3.frac (522765312169) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082F01LogY = N3.frac (-53981003439) (2145042252113) := rfl
  have hBridge7 : q11EdgeS001G032082F01LogH0 = N3.frac (72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068) (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715) := rfl
  have hBridge8 : q11EdgeS001G032082F01LogP6 = N3.frac (612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321) (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1045530624337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045530624336 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145042252113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145042252112 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53981003439 : Int) * 1 < (0 : Int) * 2145042252113 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53981003438 rfl
  have hBridge16 : q11EdgeS001G032082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082F01LogY) = N3.frac (53981003439) (2145042252113) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53981003439) (2145042252113))
  have hInt18 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53981003439 : Int) * (72196851882872322848249033804065992808950442526189342793541002255428936635571327272948053177060819434213005345460668743564068 : Int) * (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 : Int) = (-3897258509774304484869249368905713610002903107986798760903286709737816184944888907250803350219274969790410275811837742485571763824829852 : Int) * 2145042252113 * 72181608527583216923186439185115820026451698077387536872547412566329637843615902722244883991241541949870803245047587359619715 := rfl
  have hBridge22 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0) = N3.frac (-3897258509774304484869249368905713610002903107986798760903286709737816184944888907250803350219274969790410275811837742485571763824829852) (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3897258509774304484869249368905713610002903107986798760903286709737816184944888907250803350219274969790410275811837742485571763824829852 : Int) * (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 : Int) = (-7794517019548608969738498737811427220005806215973597521806573419475632369889777814501606700438549939580820551623675484971143527649659704 : Int) * 1 * 154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) = N3.frac (-7794517019548608969738498737811427220005806215973597521806573419475632369889777814501606700438549939580820551623675484971143527649659704) (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20354763697993713316198943057131715448918216228861469957637298145892597952644493826993729827064171257311737800289186256765770477774261226986342960230774140833553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53981003439 : Int) * (612197341627357236350638608038993612590525441142224550142819178223769123836025793626214346567319071758350610645009416838978896321 : Int) * (20354763697993713316198943057131715448918216228861469957637298145892597952644493826993729827064171257311737800289186256765770477774261226986342960230774140833553 : Int) = (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919 : Int) * 2145042252113 * 9489213407308413336173805284160004253290641357604189273670318713128943969193630204760577188819973899038647351407891571012596879257107416469803794881 := rfl
  have hBridge32 : ((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) = N3.frac (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919) (20354763697993713316198943057131715448918216228861469957637298145892597952644493826993729827064171257311737800289186256765770477774261226986342960230774140833553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145042252113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53981003439 : Int) * (-53981003439 : Int) * (4601206263350011052964769 : Int) = (2913948732281329826721 : Int) * 2145042252113 * 2145042252113 := rfl
  have hBridge37 : (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) = N3.frac (2913948732281329826721) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082F01LogY ^ 2) = (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogY) := pow_two q11EdgeS001G032082F01LogY
  have hBridge39 : (q11EdgeS001G032082F01LogY ^ 2) = N3.frac (2913948732281329826721) (4601206263350011052964769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4601206263350011052964769 - (2913948732281329826721 : Int) * 1) * (4601206263350011052964769 : Int) = (4598292314617729723138048 : Int) * 1 * 4601206263350011052964769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2)) = N3.frac (4598292314617729723138048) (4601206263350011052964769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20354763697993713316198943057131715448918216228861469957637298145892597952644493826993729827064171257311737800289186256765770477774261226986342960230774140833553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4601206263350011052964769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20341873004884365323264342395309108939508177687666925688182925707490914091499092967541199262602163457819221067485241433277438702336011330461583330570216958590976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4598292314617729723138048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919 : Int) * 4601206263350011052964769 * (20341873004884365323264342395309108939508177687666925688182925707490914091499092967541199262602163457819221067485241433277438702336011330461583330570216958590976 : Int) = (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919 : Int) * 20354763697993713316198943057131715448918216228861469957637298145892597952644493826993729827064171257311737800289186256765770477774261226986342960230774140833553 * (4598292314617729723138048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))) = N3.frac (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919) (20341873004884365323264342395309108939508177687666925688182925707490914091499092967541199262602163457819221067485241433277438702336011330461583330570216958590976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20341873004884365323264342395309108939508177687666925688182925707490914091499092967541199262602163457819221067485241433277438702336011330461583330570216958590976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919 : Int) * (10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 : Int) = (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919 : Int) * 1 * 20341873004884365323264342395309108939508177687666925688182925707490914091499092967541199262602163457819221067485241433277438702336011330461583330570216958590976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2)))) = N3.frac (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919) (10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G032082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G032082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G032082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522765312169 : Int) * 1099511627776 - (1045530624337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G032082F01LogUp - q11EdgeS001G032082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045530624337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1045530624337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1045530624337 : Int) = (1 : Int) * 1099511627776 * (1045530624337 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082F01LogUp - q11EdgeS001G032082F01LogDown) / q11EdgeS001G032082F01LogDown) = N3.frac (1) (1045530624337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7794517019548608969738498737811427220005806215973597521806573419475632369889777814501606700438549939580820551623675484971143527649659704 : Int) * 10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 - (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919 : Int) * 154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795) * (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) = (-17920733853573730608866927250832411782078211845309496127909698593005680786245925944081872183766534160490437711703783183265666007189828621498169954754912498086061 : Int) * 154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 * 10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) = N3.frac (-17920733853573730608866927250832411782078211845309496127909698593005680786245925944081872183766534160490437711703783183265666007189828621498169954754912498086061) (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17920733853573730608866927250832411782078211845309496127909698593005680786245925944081872183766534160490437711703783183265666007189828621498169954754912498086061 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080) * (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 : Int) = (92418012675429391770721098908084735362141700758863519349385467637943643320875816275042805507709187444979853664048076439020134759304871199651877277299202247920096516032288674019 : Int) * 355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) + ((q11EdgeS001G032082F01LogK : Rat) * L2.lo)) = N3.frac (92418012675429391770721098908084735362141700758863519349385467637943643320875816275042805507709187444979853664048076439020134759304871199651877277299202247920096516032288674019) (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7794517019548608969738498737811427220005806215973597521806573419475632369889777814501606700438549939580820551623675484971143527649659704 : Int) * 10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 + (33047026803733028831925358510399087247348187537115415529369750000852434985334525237829380922601588657597812090196003338572304311552325447919 : Int) * 154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795) * (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) = (-17920733853573730606553635374571099763843436749581560020595325465407601699190043444022201734793117393842381047121671977233819160876108387798108652946249716731731 : Int) * 154832600117146029509933254037821951098284737676132474252566930494650683354409528874665693459665177311113633142141185403735784698835207795 * 10170936502442182661632171197654554469754088843833462844091462853745457045749546483770599631301081728909610533742620716638719351168005665230791665285108479295488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) = N3.frac (-17920733853573730606553635374571099763843436749581560020595325465407601699190043444022201734793117393842381047121671977233819160876108387798108652946249716731731) (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045530624337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17920733853573730606553635374571099763843436749581560020595325465407601699190043444022201734793117393842381047121671977233819160876108387798108652946249716731731 : Int) * 1045530624337 + (1 : Int) * 355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080) * (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) = (-17920733853233250118178447936183175676426960473338081374827682320868293149800920992591166596792499493635060454911099550130977248185564899026834706438530409303891 : Int) * 355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 * 1045530624337 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) + ((q11EdgeS001G032082F01LogUp - q11EdgeS001G032082F01LogDown) / q11EdgeS001G032082F01LogDown)) = N3.frac (-17920733853233250118178447936183175676426960473338081374827682320868293149800920992591166596792499493635060454911099550130977248185564899026834706438530409303891) (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17920733853233250118178447936183175676426960473338081374827682320868293149800920992591166596792499493635060454911099550130977248185564899026834706438530409303891 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080) * (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 : Int) = (92418012675461862520777595568793271670266219662561777976213431343986321432392559911270896706952634860768815189504966075554065941568076787306063140553740105158339698514046332701 : Int) * 355982777585476393157125991917909406441393109534171199543201199881090996601234126931970987095537860511836368680991725082355177290880198283077708284978796775342080 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) + ((q11EdgeS001G032082F01LogUp - q11EdgeS001G032082F01LogDown) / q11EdgeS001G032082F01LogDown)) + ((q11EdgeS001G032082F01LogK : Rat) * L2.hi)) = N3.frac (92418012675461862520777595568793271670266219662561777976213431343986321432392559911270896706952634860768815189504966075554065941568076787306063140553740105158339698514046332701) (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993142391585 : Int) * 33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 ≤ (92418012675429391770721098908084735362141700758863519349385467637943643320875816275042805507709187444979853664048076439020134759304871199651877277299202247920096516032288674019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4115494280821229733963857645607285764618968852307171707476521084557895639615895339712435877181195313332747528660311254008760407021823401655999191327047045688200945359329951744 rfl
  have hInt115 : (92418012675429391770721098908084735362141700758863519349385467637943643320875816275042805507709187444979853664048076439020134759304871199651877277299202247920096516032288674019 : Int) * 1099511627776 < ((2993142391585 : Int)+1) * 33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29833668925801503683273041913214335790842257566585803102475375571582526857297454472983161494448315614996373935209901785614040161642746289341859646275453562311799054640670048255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) + ((q11EdgeS001G032082F01LogK : Rat) * L2.lo))) = N3.frac (2993142391585) 1099511627776 := root129_rdn_cert (2993142391585 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993142391587 : Int)-1) * 33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 < (92418012675461862520777595568793271670266219662561777976213431343986321432392559911270896706952634860768815189504966075554065941568076787306063140553740105158339698514046332701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5868298323924783696278095731172937711313071553663114843959202148597920890740304824559646341533454532744412444197771080967275191749801597702804784360411846740171668359768702975 rfl
  have hInt119 : (92418012675461862520777595568793271670266219662561777976213431343986321432392559911270896706952634860768815189504966075554065941568076787306063140553740105158339698514046332701 : Int) * 1099511627776 ≤ (2993142391587 : Int) * 33949163206622733417236899558821621555461226418892974809951896656140422496913349812695597371629510928329121463870213039622800568664569690997858837602500608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28080864882697949720958803827648683844148154865229859965992694507542501606173044988135951030096056395584709019672441958655525376914768093295054053242088761259828331640231297024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) + ((q11EdgeS001G032082F01LogUp - q11EdgeS001G032082F01LogDown) / q11EdgeS001G032082F01LogDown)) + ((q11EdgeS001G032082F01LogK : Rat) * L2.hi))) = N3.frac (2993142391587) 1099511627776 := root129_rup_cert (2993142391587 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082F01LogPositive.lo = N3.frac (2993142391585) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G032082F01LogPositive.hi = N3.frac (2993142391587) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993142391585 : Int) * 1099511627776 = (2993142391585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) + ((q11EdgeS001G032082F01LogK : Rat) * L2.lo))) = q11EdgeS001G032082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993142391587 : Int) * 1099511627776 = (2993142391587 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082F01LogY * q11EdgeS001G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F01LogY) * q11EdgeS001G032082F01LogP6) / ((1 : Rat) - (q11EdgeS001G032082F01LogY ^ 2))))) + ((q11EdgeS001G032082F01LogUp - q11EdgeS001G032082F01LogDown) / q11EdgeS001G032082F01LogDown)) + ((q11EdgeS001G032082F01LogK : Rat) * L2.hi))) = q11EdgeS001G032082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082F01LogValue : QI := ⟨((2993142391585 : Rat) / 1099511627776), ((2993142391587 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082F01LogValue_exact : logI q11EdgeS001G032082F01LogArgument = q11EdgeS001G032082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082F01LogArgument q11EdgeS001G032082F01LogK q11EdgeS001G032082F01LogPositive q11EdgeS001G032082F01LogValue q11EdgeS001G032082F01LogK_exact q11EdgeS001G032082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F01LogArgument = N3.frac (382722580801021997705477196427789241926162841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (382722580801021997705477196427789241926162841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382722580801021997705477196427789241926162840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F01LogPositive.lo = N3.frac (2993142391585) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082F01LogPositive.hi = N3.frac (2993142391587) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082F01LogValue.lo = N3.frac (2993142391585) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082F01LogValue.hi = N3.frac (2993142391587) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993142391585 : Int) * 1099511627776 = (2993142391585 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082F01LogPositive.lo = q11EdgeS001G032082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993142391587 : Int) * 1099511627776 = (2993142391587 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082F01LogPositive.hi = q11EdgeS001G032082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082F01AtanMagnitude : Rat := ((19552911789573000089029 : Rat) / 637354964050000000000)
def q11EdgeS001G032082F01AtanReduced : Rat := ((637354964050000000000 : Rat) / 19552911789573000089029)
def q11EdgeS001G032082F01AtanRatio : Rat := ((637354964050000000000 : Rat) / 19552911789573000089029)
def q11EdgeS001G032082F01AtanDown : Rat := ((17920072507 : Rat) / 549755813888)
def q11EdgeS001G032082F01AtanUp : Rat := ((35840145015 : Rat) / 1099511627776)
def q11EdgeS001G032082F01AtanIndex : Nat := 0
theorem q11EdgeS001G032082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082F01AtanArgument = q11EdgeS001G032082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082F01AtanArgument = N3.frac (19552911789573000089029) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (19552911789573000089029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19552911789573000089029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082F01AtanMagnitude = N3.frac (19552911789573000089029) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19552911789573000089029 : Int) * 637354964050000000000 = (19552911789573000089029 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082F01AtanArgument = q11EdgeS001G032082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082F01AtanMagnitude = q11EdgeS001G032082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G032082F01AtanMagnitude = N3.frac (19552911789573000089029) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (19552911789573000089029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18915556825523000089028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (19552911789573000089029 : Int) = (637354964050000000000 : Int) * 1 * (19552911789573000089029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082F01AtanMagnitude) = N3.frac (637354964050000000000) (19552911789573000089029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082F01AtanReduced = N3.frac (637354964050000000000) (19552911789573000089029) := rfl
  have hInt14 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 19552911789573000089029 = (637354964050000000000 : Int) * 19552911789573000089029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082F01AtanMagnitude) = q11EdgeS001G032082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082F01AtanIndex_exact : atIdx q11EdgeS001G032082F01AtanReduced = q11EdgeS001G032082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G032082F01AtanReduced = N3.frac (637354964050000000000) (19552911789573000089029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19552911789573000089029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19552911789573000089028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 19552911789573000089029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14454072077173000089028 rfl
  have hBridge13 : q11EdgeS001G032082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082F01AtanIndex]
theorem q11EdgeS001G032082F01AtanRatio_exact : (q11EdgeS001G032082F01AtanReduced - (q11EdgeS001G032082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082F01AtanReduced * ((q11EdgeS001G032082F01AtanIndex : Rat) / 4)) = q11EdgeS001G032082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G032082F01AtanReduced = N3.frac (637354964050000000000) (19552911789573000089029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 19552911789573000089029) * (19552911789573000089029 : Int) = (637354964050000000000 : Int) * 19552911789573000089029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082F01AtanReduced - ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (19552911789573000089029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19552911789573000089029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082F01AtanReduced * ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082F01AtanReduced * ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (19552911789573000089029 : Int) = (637354964050000000000 : Int) * 19552911789573000089029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F01AtanReduced - ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F01AtanReduced * ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (19552911789573000089029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082F01AtanRatio = N3.frac (637354964050000000000) (19552911789573000089029) := rfl
  have hInt35 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19552911789573000089029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 19552911789573000089029 = (637354964050000000000 : Int) * 19552911789573000089029 := rfl
  have hBridge38 : ((q11EdgeS001G032082F01AtanReduced - ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F01AtanReduced * ((q11EdgeS001G032082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082F01AtanDown_exact : rdn q11EdgeS001G032082F01AtanRatio = q11EdgeS001G032082F01AtanDown := by
  have hBridge1 : q11EdgeS001G032082F01AtanRatio = N3.frac (637354964050000000000) (19552911789573000089029) := rfl
  have hInt2 : 0 < (19552911789573000089029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35840145014 : Int) * 19552911789573000089029 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9482885122965729548594 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((35840145014 : Int)+1) * 19552911789573000089029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10070026666607270540434 rfl
  have hBridge5 : (rdn q11EdgeS001G032082F01AtanRatio) = N3.frac (35840145014) 1099511627776 := root129_rdn_cert (35840145014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35840145014 : Int) * 549755813888 = (17920072507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082F01AtanRatio) = q11EdgeS001G032082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082F01AtanUp_exact : rup q11EdgeS001G032082F01AtanRatio = q11EdgeS001G032082F01AtanUp := by
  have hBridge1 : q11EdgeS001G032082F01AtanRatio = N3.frac (637354964050000000000) (19552911789573000089029) := rfl
  have hInt2 : 0 < (19552911789573000089029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35840145015 : Int)-1) * 19552911789573000089029 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9482885122965729548593 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (35840145015 : Int) * 19552911789573000089029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10070026666607270540435 rfl
  have hBridge5 : (rup q11EdgeS001G032082F01AtanRatio) = N3.frac (35840145015) 1099511627776 := root129_rup_cert (35840145015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F01AtanUp = N3.frac (35840145015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35840145015 : Int) * 1099511627776 = (35840145015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082F01AtanRatio) = q11EdgeS001G032082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082F01AtanH0 : Rat := ((8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G032082F01AtanH1 : Rat := ((9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G032082F01AtanH2 : Rat := ((19117132948152009810821394988379888094042982432074089630449927327078921837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G032082F01AtanH3 : Rat := ((9035574620881868692711668479895798368137153950415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G032082F01AtanH4 : Rat := ((3321655842952324995056543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G032082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F01AtanP1 : Rat := ((321128998656137265049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G032082F01AtanP2 : Rat := ((103123833777893409381807692389981676972401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G032082F01AtanP3 : Rat := ((33116053478676855361978370634308458264939274640091774794912649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G032082F01AtanP4 : Rat := ((10634525093050589686898495775932338635433174929424497776347655391190120393715704801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G032082F01AtanP5 : Rat := ((3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G032082F01AtanP6 : Rat := ((1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G032082F01AtanH6_exact : hsum (-q11EdgeS001G032082F01AtanDown ^ 2) 6 0 = q11EdgeS001G032082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge8 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (-321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082F01AtanH5_exact : hsum (-q11EdgeS001G032082F01AtanDown ^ 2) 5 1 = q11EdgeS001G032082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge8 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (-321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-321128998656137265049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH6)) = q11EdgeS001G032082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F01AtanDown ^ 2) 5 0 q11EdgeS001G032082F01AtanH6 q11EdgeS001G032082F01AtanH5 q11EdgeS001G032082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_26818803711b4173 : q11EdgeS001G032082F01AtanH4 = N3.frac (3321655842952324995056543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanH4_exact : hsum (-q11EdgeS001G032082F01AtanDown ^ 2) 4 2 = q11EdgeS001G032082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge8 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (-321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F01AtanH4 = N3.frac (3321655842952324995056543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26818803711b4173
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-321128998656137265049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-321128998656137265049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH5) = N3.frac (-321128998656137265049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-321128998656137265049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321655842952324995056543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH5)) = N3.frac (3321655842952324995056543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321655842952324995056543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321655842952324995056543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH5)) = q11EdgeS001G032082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F01AtanDown ^ 2) 4 1 q11EdgeS001G032082F01AtanH5 q11EdgeS001G032082F01AtanH4 q11EdgeS001G032082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_531c61b9ee1ca3c3 : q11EdgeS001G032082F01AtanH3 = N3.frac (9035574620881868692711668479895798368137153950415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanH3_exact : hsum (-q11EdgeS001G032082F01AtanDown ^ 2) 3 3 = q11EdgeS001G032082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge8 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (-321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F01AtanH3 = N3.frac (9035574620881868692711668479895798368137153950415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_531c61b9ee1ca3c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F01AtanH4 = N3.frac (3321655842952324995056543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26818803711b4173
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-321128998656137265049 : Int) * (3321655842952324995056543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1066680014727587667661631790886116569132665607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH4) = N3.frac (-1066680014727587667661631790886116569132665607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1066680014727587667661631790886116569132665607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035574620881868692711668479895798368137153950415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH4)) = N3.frac (9035574620881868692711668479895798368137153950415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035574620881868692711668479895798368137153950415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035574620881868692711668479895798368137153950415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH4)) = q11EdgeS001G032082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F01AtanDown ^ 2) 3 2 q11EdgeS001G032082F01AtanH4 q11EdgeS001G032082F01AtanH3 q11EdgeS001G032082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b45bde6ed0423aa : q11EdgeS001G032082F01AtanH2 = N3.frac (19117132948152009810821394988379888094042982432074089630449927327078921837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanH2_exact : hsum (-q11EdgeS001G032082F01AtanDown ^ 2) 2 4 = q11EdgeS001G032082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge8 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (-321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F01AtanH2 = N3.frac (19117132948152009810821394988379888094042982432074089630449927327078921837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4b45bde6ed0423aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F01AtanH3 = N3.frac (9035574620881868692711668479895798368137153950415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_531c61b9ee1ca3c3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-321128998656137265049 : Int) * (9035574620881868692711668479895798368137153950415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2901585030286601589549652370405292030298327756444380092117964258545335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH3) = N3.frac (-2901585030286601589549652370405292030298327756444380092117964258545335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2901585030286601589549652370405292030298327756444380092117964258545335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19117132948152009810821394988379888094042982432074089630449927327078921837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH3)) = N3.frac (19117132948152009810821394988379888094042982432074089630449927327078921837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19117132948152009810821394988379888094042982432074089630449927327078921837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19117132948152009810821394988379888094042982432074089630449927327078921837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH3)) = q11EdgeS001G032082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F01AtanDown ^ 2) 2 3 q11EdgeS001G032082F01AtanH3 q11EdgeS001G032082F01AtanH2 q11EdgeS001G032082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e17e9a16ca3e8ff : q11EdgeS001G032082F01AtanH1 = N3.frac (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanH1_exact : hsum (-q11EdgeS001G032082F01AtanDown ^ 2) 1 5 = q11EdgeS001G032082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge8 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (-321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F01AtanH1 = N3.frac (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e17e9a16ca3e8ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F01AtanH2 = N3.frac (19117132948152009810821394988379888094042982432074089630449927327078921837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4b45bde6ed0423aa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-321128998656137265049 : Int) * (19117132948152009810821394988379888094042982432074089630449927327078921837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6139065760816304190413830165565621098882687626805595266820823038377578864166499978304822975013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH2) = N3.frac (-6139065760816304190413830165565621098882687626805595266820823038377578864166499978304822975013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6139065760816304190413830165565621098882687626805595266820823038377578864166499978304822975013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH2)) = N3.frac (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH2)) = q11EdgeS001G032082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F01AtanDown ^ 2) 1 4 q11EdgeS001G032082F01AtanH2 q11EdgeS001G032082F01AtanH1 q11EdgeS001G032082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_59713f6a2553b704 : q11EdgeS001G032082F01AtanH0 = N3.frac (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanH0_exact : hsum (-q11EdgeS001G032082F01AtanDown ^ 2) 0 6 = q11EdgeS001G032082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge8 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (-321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F01AtanH0 = N3.frac (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59713f6a2553b704
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F01AtanH1 = N3.frac (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e17e9a16ca3e8ff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-321128998656137265049 : Int) * (9630833693960477231615250508216593333456288106599498894142683306003277824560207856570606155195867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3092739980365315585087404717073450769246540528805469215833729731084840182491779614488491695115881250485607414288352483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH1) = N3.frac (-3092739980365315585087404717073450769246540528805469215833729731084840182491779614488491695115881250485607414288352483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3092739980365315585087404717073450769246540528805469215833729731084840182491779614488491695115881250485607414288352483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH1)) = N3.frac (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F01AtanDown ^ 2)) * q11EdgeS001G032082F01AtanH1)) = q11EdgeS001G032082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F01AtanDown ^ 2) 0 5 q11EdgeS001G032082F01AtanH1 q11EdgeS001G032082F01AtanH0 q11EdgeS001G032082F01AtanH1_exact hBridge33
theorem q11EdgeS001G032082F01AtanP0_exact : (q11EdgeS001G032082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6dab3ad567a59f38 : q11EdgeS001G032082F01AtanP1 = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanP1_exact : (q11EdgeS001G032082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G032082F01AtanP1 = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6dab3ad567a59f38
  have hBridge2 : q11EdgeS001G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge10 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (321128998656137265049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01AtanP0 * (q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321128998656137265049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (321128998656137265049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F01AtanP0 * (q11EdgeS001G032082F01AtanDown ^ 2)) = q11EdgeS001G032082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01AtanDown ^ 2) 0 q11EdgeS001G032082F01AtanP0 q11EdgeS001G032082F01AtanP1 q11EdgeS001G032082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6b9905265f08a0b : q11EdgeS001G032082F01AtanP2 = N3.frac (103123833777893409381807692389981676972401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanP2_exact : (q11EdgeS001G032082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G032082F01AtanP2 = N3.frac (103123833777893409381807692389981676972401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b6b9905265f08a0b
  have hBridge2 : q11EdgeS001G032082F01AtanP1 = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6dab3ad567a59f38
  have hBridge3 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge10 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321128998656137265049 : Int) * (321128998656137265049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (103123833777893409381807692389981676972401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01AtanP1 * (q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (103123833777893409381807692389981676972401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103123833777893409381807692389981676972401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (103123833777893409381807692389981676972401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F01AtanP1 * (q11EdgeS001G032082F01AtanDown ^ 2)) = q11EdgeS001G032082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01AtanDown ^ 2) 1 q11EdgeS001G032082F01AtanP1 q11EdgeS001G032082F01AtanP2 q11EdgeS001G032082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f918b6585a46df2 : q11EdgeS001G032082F01AtanP3 = N3.frac (33116053478676855361978370634308458264939274640091774794912649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanP3_exact : (q11EdgeS001G032082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G032082F01AtanP3 = N3.frac (33116053478676855361978370634308458264939274640091774794912649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f918b6585a46df2
  have hBridge2 : q11EdgeS001G032082F01AtanP2 = N3.frac (103123833777893409381807692389981676972401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b6b9905265f08a0b
  have hBridge3 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge10 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103123833777893409381807692389981676972401 : Int) * (321128998656137265049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33116053478676855361978370634308458264939274640091774794912649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01AtanP2 * (q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (33116053478676855361978370634308458264939274640091774794912649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33116053478676855361978370634308458264939274640091774794912649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33116053478676855361978370634308458264939274640091774794912649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F01AtanP2 * (q11EdgeS001G032082F01AtanDown ^ 2)) = q11EdgeS001G032082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01AtanDown ^ 2) 2 q11EdgeS001G032082F01AtanP2 q11EdgeS001G032082F01AtanP3 q11EdgeS001G032082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_426fa0cd76370bb8 : q11EdgeS001G032082F01AtanP4 = N3.frac (10634525093050589686898495775932338635433174929424497776347655391190120393715704801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanP4_exact : (q11EdgeS001G032082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G032082F01AtanP4 = N3.frac (10634525093050589686898495775932338635433174929424497776347655391190120393715704801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_426fa0cd76370bb8
  have hBridge2 : q11EdgeS001G032082F01AtanP3 = N3.frac (33116053478676855361978370634308458264939274640091774794912649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f918b6585a46df2
  have hBridge3 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge10 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33116053478676855361978370634308458264939274640091774794912649 : Int) * (321128998656137265049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10634525093050589686898495775932338635433174929424497776347655391190120393715704801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01AtanP3 * (q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (10634525093050589686898495775932338635433174929424497776347655391190120393715704801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10634525093050589686898495775932338635433174929424497776347655391190120393715704801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10634525093050589686898495775932338635433174929424497776347655391190120393715704801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F01AtanP3 * (q11EdgeS001G032082F01AtanDown ^ 2)) = q11EdgeS001G032082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01AtanDown ^ 2) 3 q11EdgeS001G032082F01AtanP3 q11EdgeS001G032082F01AtanP4 q11EdgeS001G032082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96b25203c216a452 : q11EdgeS001G032082F01AtanP5 = N3.frac (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanP5_exact : (q11EdgeS001G032082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G032082F01AtanP5 = N3.frac (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_96b25203c216a452
  have hBridge2 : q11EdgeS001G032082F01AtanP4 = N3.frac (10634525093050589686898495775932338635433174929424497776347655391190120393715704801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_426fa0cd76370bb8
  have hBridge3 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge10 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10634525093050589686898495775932338635433174929424497776347655391190120393715704801 : Int) * (321128998656137265049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01AtanP4 * (q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F01AtanP4 * (q11EdgeS001G032082F01AtanDown ^ 2)) = q11EdgeS001G032082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01AtanDown ^ 2) 4 q11EdgeS001G032082F01AtanP4 q11EdgeS001G032082F01AtanP5 q11EdgeS001G032082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_332b921503169d87 : q11EdgeS001G032082F01AtanP6 = N3.frac (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanP6_exact : (q11EdgeS001G032082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G032082F01AtanP6 = N3.frac (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_332b921503169d87
  have hBridge2 : q11EdgeS001G032082F01AtanP5 = N3.frac (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_96b25203c216a452
  have hBridge3 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17920072507 : Int) * (17920072507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (321128998656137265049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F01AtanDown ^ 2) = (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanDown) := pow_two q11EdgeS001G032082F01AtanDown
  have hBridge10 : (q11EdgeS001G032082F01AtanDown ^ 2) = N3.frac (321128998656137265049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3415054394314900839112023829590648667485666551372449769167134241935314078112315583930581032967578800249 : Int) * (321128998656137265049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F01AtanP5 * (q11EdgeS001G032082F01AtanDown ^ 2)) = N3.frac (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F01AtanP5 * (q11EdgeS001G032082F01AtanDown ^ 2)) = q11EdgeS001G032082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F01AtanDown ^ 2) 5 q11EdgeS001G032082F01AtanP5 q11EdgeS001G032082F01AtanP6 q11EdgeS001G032082F01AtanP5_exact hBridge19
def q11EdgeS001G032082F01AtanSeries : QI := ⟨((614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Rat) / (45045 * 2 ^ 507)), ((614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G032082F01AtanShifted : QI := ⟨((614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Rat) / (45045 * 2 ^ 507)), ((614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G032082F01AtanPositive : QI := ⟨((553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721 : Rat) / (859165191650390625 * 2 ^ 507)), ((553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G032082F01AtanValue : QI := ⟨((1691281366781 : Rat) / 1099511627776), ((1691281366783 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_245bdc989ca19903 : q11EdgeS001G032082F01AtanSeries.lo = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9dcf6c318ec92038 : q11EdgeS001G032082F01AtanSeries.hi = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanSeries_exact : atser q11EdgeS001G032082F01AtanRatio = q11EdgeS001G032082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082F01AtanRatio q11EdgeS001G032082F01AtanDown q11EdgeS001G032082F01AtanUp q11EdgeS001G032082F01AtanH0 q11EdgeS001G032082F01AtanP6 q11EdgeS001G032082F01AtanSeries
    q11EdgeS001G032082F01AtanDown_exact q11EdgeS001G032082F01AtanUp_exact q11EdgeS001G032082F01AtanH0_exact q11EdgeS001G032082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F01AtanDown = N3.frac (17920072507) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G032082F01AtanUp = N3.frac (35840145015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082F01AtanH0 = N3.frac (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59713f6a2553b704
  have hBridge7 : q11EdgeS001G032082F01AtanP6 = N3.frac (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_332b921503169d87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17920072507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17920072507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17920072507 : Int) * (8734696154132074394529912527890774346645236440089611983868379815594446419864729645572739192988163011254792215716151163677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (156526388408660820804294156680170336068258189212564408328417480640067769150502520380615897880948547154421333556852613784064264728239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanH0) = N3.frac (156526388408660820804294156680170336068258189212564408328417480640067769150502520380615897880948547154421333556852613784064264728239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17920072507 : Int) * (1096672998002585453212751672791166242038630732914231781604271962552631818799976498910853888559276399054823978784771540197201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19652459640675397495035966073403238126422974228821584938552342349890350996570864590378508212265130838516311967945335747763906998452907 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanP6) = N3.frac (19652459640675397495035966073403238126422974228821584938552342349890350996570864590378508212265130838516311967945335747763906998452907) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19652459640675397495035966073403238126422974228821584938552342349890350996570864590378508212265130838516311967945335747763906998452907 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19652459640675397495035966073403238126422974228821584938552342349890350996570864590378508212265130838516311967945335747763906998452907 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanP6) / (13 : Rat)) = N3.frac (19652459640675397495035966073403238126422974228821584938552342349890350996570864590378508212265130838516311967945335747763906998452907) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((156526388408660820804294156680170336068258189212564408328417480640067769150502520380615897880948547154421333556852613784064264728239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19652459640675397495035966073403238126422974228821584938552342349890350996570864590378508212265130838516311967945335747763906998452907 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanH0) - ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanP6) / (13 : Rat))) = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((156526388408660820804294156680170336068258189212564408328417480640067769150502520380615897880948547154421333556852613784064264728239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19652459640675397495035966073403238126422974228821584938552342349890350996570864590378508212265130838516311967945335747763906998452907 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (614993575294338741905136366113214637378850449390739189019099328060890132451606753771444694816857322082545150486687879958207599231867061799243458822912760963 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanH0) + ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanP6) / (13 : Rat))) = N3.frac (614993575294338741905136366113214637378850449390739189019099328060890132451606753771444694816857322082545150486687879958207599231867061799243458822912760963) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35840145015 : Int) * 549755813888 - (17920072507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G032082F01AtanUp - q11EdgeS001G032082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((614993575294338741905136366113214637378850449390739189019099328060890132451606753771444694816857322082545150486687879958207599231867061799243458822912760963 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanH0) + ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F01AtanUp - q11EdgeS001G032082F01AtanDown)) = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082F01AtanSeries.lo = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_245bdc989ca19903
  have hBridge52 : q11EdgeS001G032082F01AtanSeries.hi = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9dcf6c318ec92038
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanH0) - ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanP6) / (13 : Rat))) = q11EdgeS001G032082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanH0) + ((q11EdgeS001G032082F01AtanDown * q11EdgeS001G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F01AtanUp - q11EdgeS001G032082F01AtanDown)) = q11EdgeS001G032082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7255e756ff9aa82f : q11EdgeS001G032082F01AtanShifted.lo = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c22b1d017fa05450 : q11EdgeS001G032082F01AtanShifted.hi = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanShifted_exact : atanS q11EdgeS001G032082F01AtanReduced = q11EdgeS001G032082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082F01AtanReduced q11EdgeS001G032082F01AtanRatio q11EdgeS001G032082F01AtanIndex q11EdgeS001G032082F01AtanSeries q11EdgeS001G032082F01AtanShifted
    q11EdgeS001G032082F01AtanIndex_exact q11EdgeS001G032082F01AtanRatio_exact q11EdgeS001G032082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F01AtanSeries.lo = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_245bdc989ca19903
  have hBridge5 : q11EdgeS001G032082F01AtanSeries.hi = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9dcf6c318ec92038
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082F01AtanSeries.lo) = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082F01AtanSeries.hi) = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082F01AtanShifted.lo = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7255e756ff9aa82f
  have hBridge17 : q11EdgeS001G032082F01AtanShifted.hi = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c22b1d017fa05450
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082F01AtanSeries.lo) = q11EdgeS001G032082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082F01AtanSeries.hi) = q11EdgeS001G032082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8824881d1d6da7ae : q11EdgeS001G032082F01AtanPositive.lo = N3.frac (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05f2490c76b2e363 : q11EdgeS001G032082F01AtanPositive.hi = N3.frac (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F01AtanPositive_exact : atanP q11EdgeS001G032082F01AtanMagnitude = q11EdgeS001G032082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082F01AtanMagnitude q11EdgeS001G032082F01AtanReduced q11EdgeS001G032082F01AtanShifted q11EdgeS001G032082F01AtanPositive
    q11EdgeS001G032082F01AtanReduced_exact q11EdgeS001G032082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F01AtanMagnitude = N3.frac (19552911789573000089029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (19552911789573000089029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18915556825523000089028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082F01AtanShifted.lo = N3.frac (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7255e756ff9aa82f
  have hBridge24 : q11EdgeS001G032082F01AtanShifted.hi = N3.frac (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c22b1d017fa05450
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (614993575311504167130842404939213666580026374225022099582617837031892418248277270125831455358644332386804793533672060147705128690891165078598139097768942723 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F01AtanShifted.hi) = N3.frac (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (614993575294338741768944820803334132738251204502054748802988116655156548827439021286704562410621230471222088575690523247289557294005885067239583323634115453 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F01AtanShifted.lo) = N3.frac (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082F01AtanPositive.lo = N3.frac (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8824881d1d6da7ae
  have hBridge46 : q11EdgeS001G032082F01AtanPositive.hi = N3.frac (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f2490c76b2e363
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F01AtanShifted.hi) = q11EdgeS001G032082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F01AtanShifted.lo) = q11EdgeS001G032082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082F01AtanValue_exact : atanI q11EdgeS001G032082F01AtanArgument = q11EdgeS001G032082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082F01AtanArgument q11EdgeS001G032082F01AtanMagnitude q11EdgeS001G032082F01AtanPositive q11EdgeS001G032082F01AtanValue
    q11EdgeS001G032082F01AtanMagnitude_exact q11EdgeS001G032082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F01AtanArgument = N3.frac (19552911789573000089029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (19552911789573000089029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19552911789573000089029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F01AtanPositive.lo = N3.frac (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8824881d1d6da7ae
  have hBridge10 : q11EdgeS001G032082F01AtanPositive.hi = N3.frac (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f2490c76b2e363
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691281366781 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183860291142244233842211519346522953287773730023150157896628151483359266260947957023647333635669313777349597410966128404526574903667799361502759525510225742201263275114496 rfl
  have hInt13 : (553733135931357038559619091772622992673676445533902051821017142126256132871783081917060549882835607099840956568595502866695180265380209294176000385949290958035673089163721 : Int) * 1099511627776 < ((1691281366781 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 176124767287154473518003641526521977892887014517889523358925705147232400875401079413649788700317875575340077116685100595986587501384465116249153377964974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G032082F01AtanPositive.lo) = N3.frac (1691281366781) 1099511627776 := root129_rdn_cert (1691281366781 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691281366783 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183860295977426737983009933539645047021293929524301713923911344992776433141007211839019121538671606792078294366412862283648233564227538148597171222824767210190240871350271 rfl
  have hInt17 : (553733135931684443067375620766092151391480618294958395685821464380316919607773494801423661663723481392660962401184205310124880228687816635684275956239758183859186071649847 : Int) * 1099511627776 ≤ (1691281366783 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176124762451971969377205227333399884159366815016737967331642511637815233995341824598278000797315582560611380161238366716864928840824726329154741680650432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G032082F01AtanPositive.hi) = N3.frac (1691281366783) 1099511627776 := root129_rup_cert (1691281366783 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082F01AtanValue.lo = N3.frac (1691281366781) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G032082F01AtanValue.hi = N3.frac (1691281366783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691281366781 : Int) * 1099511627776 = (1691281366781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082F01AtanPositive.lo) = q11EdgeS001G032082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691281366783 : Int) * 1099511627776 = (1691281366783 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082F01AtanPositive.hi) = q11EdgeS001G032082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082F01 : EV := ⟨⟨((881430613871 : Rat) / 549755813888), ((1762861227747 : Rat) / 1099511627776)⟩, ⟨((2993142391585 : Rat) / 2199023255552), ((2993142391587 : Rat) / 2199023255552)⟩, ⟨((1691281366781 : Rat) / 1099511627776), ((1691281366783 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G032082F01AtU_exact : edge q11EdgeS001G032082F01U q11EdgeS001G032082Y = q11EdgeS001G032082F01 := by
  refine q11Edge082_exact q11EdgeS001G032082F01U q11EdgeS001G032082Y q11EdgeS001G032082F01LogArgument q11EdgeS001G032082F01AtanArgument q11EdgeS001G032082F01LogValue q11EdgeS001G032082F01AtanValue q11EdgeS001G032082F01
    q11EdgeS001G032082F01LogArgument_exact q11EdgeS001G032082F01AtanArgument_exact q11EdgeS001G032082F01LogValue_exact q11EdgeS001G032082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F01U = N3.frac (19552911789573000089029) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (19552911789573000089029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19552911789573000089029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082F01LogValue.lo = N3.frac (2993142391585) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082F01LogValue.hi = N3.frac (2993142391587) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993142391585 : Int) * (2199023255552 : Int) = (2993142391585 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.lo) = N3.frac (2993142391585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993142391587 : Int) * (2199023255552 : Int) = (2993142391587 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.hi) = N3.frac (2993142391587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082F01AtanValue.lo = N3.frac (1691281366781) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G032082F01AtanValue.hi = N3.frac (1691281366783) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993142391585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794119136033 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.lo) - (1 : Rat)) = N3.frac (794119136033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19552911789573000089029 : Int) * (794119136033 : Int) * (11029184666844484385639455784960000 : Int) = (15527341417265170728683541561881957 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.lo) - (1 : Rat))) = N3.frac (15527341417265170728683541561881957) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (1691281366781 : Int) * (8616550520972253426280824832 : Int) = (1684291523004904873786015625 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.lo) = N3.frac (1684291523004904873786015625) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15527341417265170728683541561881957 : Int) * 8616550520972253426280824832 + (1684291523004904873786015625 : Int) * 11029184666844484385639455784960000) * (11029184666844484385639455784960000 : Int) = (17683234566711448967129641561881957 : Int) * 11029184666844484385639455784960000 * 8616550520972253426280824832 := rfl
  have hBridge57 : ((q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.lo)) = N3.frac (17683234566711448967129641561881957) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993142391587 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794119136035 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.hi) - (1 : Rat)) = N3.frac (794119136035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19552911789573000089029 : Int) * (794119136035 : Int) * (2205836933368896877127891156992000 : Int) = (3105468283460855310452537512412003 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.hi) - (1 : Rat))) = N3.frac (3105468283460855310452537512412003) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (1691281366783 : Int) * (8616550520972253426280824832 : Int) = (1684291523006896608048671875 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.hi) = N3.frac (1684291523006896608048671875) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3105468283460855310452537512412003 : Int) * 8616550520972253426280824832 + (1684291523006896608048671875 : Int) * 2205836933368896877127891156992000) * (2205836933368896877127891156992000 : Int) = (3536646913350620842112997512412003 : Int) * 2205836933368896877127891156992000 * 8616550520972253426280824832 := rfl
  have hBridge77 : ((q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.hi)) = N3.frac (3536646913350620842112997512412003) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11029184666844484385639455784960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1762861227742 : Int) * 11029184666844484385639455784960000 ≤ (17683234566711448967129641561881957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3026332094946493292943636674117632 rfl
  have hInt80 : (17683234566711448967129641561881957 : Int) * 1099511627776 < ((1762861227742 : Int)+1) * 11029184666844484385639455784960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8002852571897991092695819110842367 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.lo))) = N3.frac (1762861227742) 1099511627776 := root129_rdn_cert (1762861227742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2205836933368896877127891156992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1762861227747 : Int)-1) * 2205836933368896877127891156992000 < (3536646913350620842112997512412003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942003588514274923986630190563327 rfl
  have hInt84 : (3536646913350620842112997512412003 : Int) * 1099511627776 ≤ (1762861227747 : Int) * 2205836933368896877127891156992000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263833344854621953141260966428672 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.hi))) = N3.frac (1762861227747) 1099511627776 := root129_rup_cert (1762861227747 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082F01.g.lo = N3.frac (881430613871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1762861227742 : Int) * 549755813888 = (881430613871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.lo))) = q11EdgeS001G032082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082F01.g.hi = N3.frac (1762861227747) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1762861227747 : Int) * 1099511627776 = (1762861227747 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F01AtanValue.hi))) = q11EdgeS001G032082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082F01.l.lo = N3.frac (2993142391585) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993142391585 : Int) * 2199023255552 = (2993142391585 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.lo) = q11EdgeS001G032082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082F01.l.hi = N3.frac (2993142391587) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993142391587 : Int) * 2199023255552 = (2993142391587 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F01LogValue.hi) = q11EdgeS001G032082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082F01.a.lo = N3.frac (1691281366781) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691281366781 : Int) * 1099511627776 = (1691281366781 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G032082F01AtanValue.lo = q11EdgeS001G032082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082F01.a.hi = N3.frac (1691281366783) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691281366783 : Int) * 1099511627776 = (1691281366783 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G032082F01AtanValue.hi = q11EdgeS001G032082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082F01_exact : edge (q11EdgeS001G032082X + frequencyEdge 1) q11EdgeS001G032082Y = q11EdgeS001G032082F01 := by
  rw [q11EdgeS001G032082F01U_exact]
  exact q11EdgeS001G032082F01AtU_exact

end Li2Lean.P0.Q11Data
end
