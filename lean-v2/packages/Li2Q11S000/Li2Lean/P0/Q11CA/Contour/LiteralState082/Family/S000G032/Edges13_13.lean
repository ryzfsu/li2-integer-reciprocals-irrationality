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
def q11EdgeS000G032082F04U : Rat := ((32945174847327521 : Rat) / 4771335707551250)
def q11EdgeS000G032082F04LogArgument : Rat := ((1085458666102525258703989750255441 : Rat) / 22765644434153587466271376562500)
def q11EdgeS000G032082F04AtanArgument : Rat := ((32945174847327521 : Rat) / 272250585937500)
theorem q11EdgeS000G032082F04U_exact : q11EdgeS000G032082X + frequencyEdge 4 = q11EdgeS000G032082F04U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 2 + (9 : Int) * 2385667853775625) * (4771335707551250 : Int) = (32945174847327521 : Int) * 2385667853775625 * 2 := rfl
  have hBridge7 : (q11EdgeS000G032082X + frequencyEdge 4) = N3.frac (32945174847327521) (4771335707551250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082F04U = N3.frac (32945174847327521) (4771335707551250) := rfl
  have hInt9 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32945174847327521 : Int) * 4771335707551250 = (32945174847327521 : Int) * 4771335707551250 := rfl
  have hBridge12 : (q11EdgeS000G032082X + frequencyEdge 4) = q11EdgeS000G032082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082F04LogArgument_exact : q11EdgeS000G032082F04U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082F04LogArgument := by
  have hBridge1 : q11EdgeS000G032082F04U = N3.frac (32945174847327521) (4771335707551250) := rfl
  have hInt2 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32945174847327521 : Int) * (32945174847327521 : Int) * (22765644434153587466271376562500 : Int) = (1085384545720981946631235844005441 : Int) * 4771335707551250 * 4771335707551250 := rfl
  have hBridge6 : (q11EdgeS000G032082F04U * q11EdgeS000G032082F04U) = N3.frac (1085384545720981946631235844005441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04U ^ 2) = (q11EdgeS000G032082F04U * q11EdgeS000G032082F04U) := pow_two q11EdgeS000G032082F04U
  have hBridge8 : (q11EdgeS000G032082F04U ^ 2) = N3.frac (1085384545720981946631235844005441) (22765644434153587466271376562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((1085384545720981946631235844005441 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 22765644434153587466271376562500) * (22765644434153587466271376562500 : Int) = (1085458666102525258703989750255441 : Int) * 22765644434153587466271376562500 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082F04U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (1085458666102525258703989750255441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082F04LogArgument = N3.frac (1085458666102525258703989750255441) (22765644434153587466271376562500) := rfl
  have hInt23 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1085458666102525258703989750255441 : Int) * 22765644434153587466271376562500 = (1085458666102525258703989750255441 : Int) * 22765644434153587466271376562500 := rfl
  have hBridge26 : ((q11EdgeS000G032082F04U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082F04AtanArgument_exact : q11EdgeS000G032082F04U / q11EdgeS000G032082Y = q11EdgeS000G032082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G032082F04U = N3.frac (32945174847327521) (4771335707551250) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32945174847327521 : Int) * 3817068566041 * (272250585937500 : Int) = (32945174847327521 : Int) * 4771335707551250 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082F04U / q11EdgeS000G032082Y) = N3.frac (32945174847327521) (272250585937500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082F04AtanArgument = N3.frac (32945174847327521) (272250585937500) := rfl
  have hInt10 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32945174847327521 : Int) * 272250585937500 = (32945174847327521 : Int) * 272250585937500 := rfl
  have hBridge13 : (q11EdgeS000G032082F04U / q11EdgeS000G032082Y) = q11EdgeS000G032082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082F04LogK : Int := 6
def q11EdgeS000G032082F04LogDown : Rat := ((409565341807 : Rat) / 549755813888)
def q11EdgeS000G032082F04LogUp : Rat := ((819130683615 : Rat) / 1099511627776)
def q11EdgeS000G032082F04LogY : Rat := ((-140190472081 : Rat) / 959321155695)
theorem q11EdgeS000G032082F04LogK_exact : logRed q11EdgeS000G032082F04LogArgument = q11EdgeS000G032082F04LogK := by
  have hBridge1 : q11EdgeS000G032082F04LogArgument = N3.frac (1085458666102525258703989750255441) (22765644434153587466271376562500) := rfl
  have hInt2 : (22765644434153587466271376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9272780952820075326862441535839 : Int) * 1085458666102525258703989750255441 + (442123238515000588822150455120068 : Int) * 22765644434153587466271376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082F04LogArgument.num = (1085458666102525258703989750255441 : Int) ∧ q11EdgeS000G032082F04LogArgument.den = (22765644434153587466271376562500 : Nat) := N3.canonical hInt2 (-9272780952820075326862441535839) (442123238515000588822150455120068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1085458666102525258703989750255441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1085458666102525258703989750255441 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1085458666102525258703989750255441 = 109 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1085458666102525258703989750255441 : Int) * 1 * (728500621892914798920684050000000 : Int) = (1085458666102525258703989750255441 : Int) * 22765644434153587466271376562500 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082F04LogArgument / pow2z (5 : Int)) = N3.frac (1085458666102525258703989750255441) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (728500621892914798920684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728500621892914798920684049999999 rfl
  have hInt41 : (4 : Int) * 728500621892914798920684050000000 < (1085458666102525258703989750255441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342373510735916580429233050766322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 104 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G032082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1085458666102525258703989750255441 : Int) - (Nat.log2 22765644434153587466271376562500 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G032082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G032082F04LogDown_exact : rdn (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK) = q11EdgeS000G032082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogArgument = N3.frac (1085458666102525258703989750255441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1457001243785829597841368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1085458666102525258703989750255441 : Int) * 1 * (1457001243785829597841368100000000 : Int) = (1085458666102525258703989750255441 : Int) * 22765644434153587466271376562500 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK) = N3.frac (1085458666102525258703989750255441) (1457001243785829597841368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1457001243785829597841368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819130683614 : Int) * 1457001243785829597841368100000000 ≤ (1085458666102525258703989750255441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218353015864731966967332310729216 rfl
  have hInt18 : (1085458666102525258703989750255441 : Int) * 1099511627776 < ((819130683614 : Int)+1) * 1457001243785829597841368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238648227921097630874035789270783 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK)) = N3.frac (819130683614) 1099511627776 := root129_rdn_cert (819130683614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F04LogDown = N3.frac (409565341807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819130683614 : Int) * 549755813888 = (409565341807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK)) = q11EdgeS000G032082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F04LogUp_exact : rup (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK) = q11EdgeS000G032082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogArgument = N3.frac (1085458666102525258703989750255441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1457001243785829597841368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1085458666102525258703989750255441 : Int) * 1 * (1457001243785829597841368100000000 : Int) = (1085458666102525258703989750255441 : Int) * 22765644434153587466271376562500 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK) = N3.frac (1085458666102525258703989750255441) (1457001243785829597841368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1457001243785829597841368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819130683615 : Int)-1) * 1457001243785829597841368100000000 < (1085458666102525258703989750255441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218353015864731966967332310729215 rfl
  have hInt18 : (1085458666102525258703989750255441 : Int) * 1099511627776 ≤ (819130683615 : Int) * 1457001243785829597841368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238648227921097630874035789270784 rfl
  have hBridge19 : (rup (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK)) = N3.frac (819130683615) 1099511627776 := root129_rup_cert (819130683615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F04LogUp = N3.frac (819130683615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819130683615 : Int) * 1099511627776 = (819130683615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082F04LogArgument / pow2z q11EdgeS000G032082F04LogK)) = q11EdgeS000G032082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F04LogY_exact : logCoordinate q11EdgeS000G032082F04LogDown = q11EdgeS000G032082F04LogY := by
  have hBridge1 : q11EdgeS000G032082F04LogDown = N3.frac (409565341807) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409565341807 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140190472081 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082F04LogDown - (1 : Rat)) = N3.frac (-140190472081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409565341807 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959321155695 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082F04LogDown + (1 : Rat)) = N3.frac (959321155695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140190472081 : Int) * 549755813888 * (959321155695 : Int) = (-140190472081 : Int) * 549755813888 * (959321155695 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082F04LogDown - (1 : Rat)) / (q11EdgeS000G032082F04LogDown + (1 : Rat))) = N3.frac (-140190472081) (959321155695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082F04LogDown = ((q11EdgeS000G032082F04LogDown - (1 : Rat)) / (q11EdgeS000G032082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082F04LogDown = N3.frac (-140190472081) (959321155695) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt23 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140190472081 : Int) * 959321155695 = (-140190472081 : Int) * 959321155695 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082F04LogDown = q11EdgeS000G032082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082F04LogH0 : Rat := ((221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372 : Rat) / 220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875)
def q11EdgeS000G032082F04LogH1 : Rat := ((80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377 : Rat) / 239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875)
def q11EdgeS000G032082F04LogH2 : Rat := ((52768870794356450332425480421915198593614636626074272241116379854284832 : Rat) / 259814196183523175001313666025512444926017827828165598686234027224796875)
def q11EdgeS000G032082F04LogH3 : Rat := ((41012387225031838691182572237739370559897402737 : Rat) / 282315571674042855175636560941726414257345216875)
def q11EdgeS000G032082F04LogH4 : Rat := ((34680633648365446143092 : Rat) / 306765693254663476977675)
def q11EdgeS000G032082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F04LogP1 : Rat := ((19653368462293640470561 : Rat) / 920297079763990430933025)
def q11EdgeS000G032082F04LogP2 : Rat := ((386254891914678294170667018420315285507654721 : Rat) / 846946715022128565526909682825179242772035650625)
def q11EdgeS000G032082F04LogP3 : Rat := ((7591209711162577249748059953888604938824851188605257898041953168481 : Rat) / 779442588550569525003940998076537334778053483484496796058702081674390625)
def q11EdgeS000G032082F04LogP4 : Rat := ((149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841 : Rat) / 717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625)
def q11EdgeS000G032082F04LogP5 : Rat := ((2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801 : Rat) / 660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625)
def q11EdgeS000G032082F04LogP6 : Rat := ((57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361 : Rat) / 607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625)
theorem q11EdgeS000G032082F04LogH6_exact : hsum (q11EdgeS000G032082F04LogY ^ 2) 6 0 = q11EdgeS000G032082F04LogH6 := by
  have hBridge1 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt2 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge6 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge8 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082F04LogH5_exact : hsum (q11EdgeS000G032082F04LogY ^ 2) 5 1 = q11EdgeS000G032082F04LogH5 := by
  have hBridge1 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt2 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge6 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge8 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19653368462293640470561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920297079763990430933025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH6)) = q11EdgeS000G032082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 5 0 q11EdgeS000G032082F04LogH6 q11EdgeS000G032082F04LogH5 q11EdgeS000G032082F04LogH6_exact hBridge32
theorem q11EdgeS000G032082F04LogH4_exact : hsum (q11EdgeS000G032082F04LogY ^ 2) 4 2 = q11EdgeS000G032082F04LogH4 := by
  have hBridge1 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt2 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge6 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge8 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogH4 = N3.frac (34680633648365446143092) (306765693254663476977675) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19653368462293640470561 : Int) * (1 : Int) * (920297079763990430933025 : Int) = (1786669860208512770051 : Int) * 920297079763990430933025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH5) = N3.frac (1786669860208512770051) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (306765693254663476977675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 920297079763990430933025 + (1786669860208512770051 : Int) * 9) * (306765693254663476977675 : Int) = (34680633648365446143092 : Int) * 9 * 920297079763990430933025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH5)) = N3.frac (34680633648365446143092) (306765693254663476977675) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (306765693254663476977675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306765693254663476977675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34680633648365446143092 : Int) * 306765693254663476977675 = (34680633648365446143092 : Int) * 306765693254663476977675 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH5)) = q11EdgeS000G032082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 4 1 q11EdgeS000G032082F04LogH5 q11EdgeS000G032082F04LogH4 q11EdgeS000G032082F04LogH5_exact hBridge32
theorem q11EdgeS000G032082F04LogH3_exact : hsum (q11EdgeS000G032082F04LogY ^ 2) 3 3 = q11EdgeS000G032082F04LogH3 := by
  have hBridge1 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt2 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge6 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge8 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogH3 = N3.frac (41012387225031838691182572237739370559897402737) (282315571674042855175636560941726414257345216875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F04LogH4 = N3.frac (34680633648365446143092) (306765693254663476977675) := rfl
  have hInt19 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (306765693254663476977675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282315571674042855175636560941726414257345216875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19653368462293640470561 : Int) * (34680633648365446143092 : Int) * (282315571674042855175636560941726414257345216875 : Int) = (681591271597145094663063531778454237419514612 : Int) * 920297079763990430933025 * 306765693254663476977675 := rfl
  have hBridge23 : ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH4) = N3.frac (681591271597145094663063531778454237419514612) (282315571674042855175636560941726414257345216875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282315571674042855175636560941726414257345216875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282315571674042855175636560941726414257345216875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282315571674042855175636560941726414257345216875 + (681591271597145094663063531778454237419514612 : Int) * 7) * (282315571674042855175636560941726414257345216875 : Int) = (41012387225031838691182572237739370559897402737 : Int) * 7 * 282315571674042855175636560941726414257345216875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH4)) = N3.frac (41012387225031838691182572237739370559897402737) (282315571674042855175636560941726414257345216875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282315571674042855175636560941726414257345216875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282315571674042855175636560941726414257345216875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41012387225031838691182572237739370559897402737 : Int) * 282315571674042855175636560941726414257345216875 = (41012387225031838691182572237739370559897402737 : Int) * 282315571674042855175636560941726414257345216875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH4)) = q11EdgeS000G032082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 3 2 q11EdgeS000G032082F04LogH4 q11EdgeS000G032082F04LogH3 q11EdgeS000G032082F04LogH4_exact hBridge32
theorem q11EdgeS000G032082F04LogH2_exact : hsum (q11EdgeS000G032082F04LogY ^ 2) 2 4 = q11EdgeS000G032082F04LogH2 := by
  have hBridge1 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt2 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge6 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge8 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogH2 = N3.frac (52768870794356450332425480421915198593614636626074272241116379854284832) (259814196183523175001313666025512444926017827828165598686234027224796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F04LogH3 = N3.frac (41012387225031838691182572237739370559897402737) (282315571674042855175636560941726414257345216875) := rfl
  have hInt19 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282315571674042855175636560941726414257345216875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19653368462293640470561 : Int) * (41012387225031838691182572237739370559897402737 : Int) * (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) = (806031557651815332162747216812709608411071060441152503869574409325457 : Int) * 920297079763990430933025 * 282315571674042855175636560941726414257345216875 := rfl
  have hBridge23 : ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH3) = N3.frac (806031557651815332162747216812709608411071060441152503869574409325457) (259814196183523175001313666025512444926017827828165598686234027224796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259814196183523175001313666025512444926017827828165598686234027224796875 + (806031557651815332162747216812709608411071060441152503869574409325457 : Int) * 5) * (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) = (52768870794356450332425480421915198593614636626074272241116379854284832 : Int) * 5 * 259814196183523175001313666025512444926017827828165598686234027224796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH3)) = N3.frac (52768870794356450332425480421915198593614636626074272241116379854284832) (259814196183523175001313666025512444926017827828165598686234027224796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52768870794356450332425480421915198593614636626074272241116379854284832 : Int) * 259814196183523175001313666025512444926017827828165598686234027224796875 = (52768870794356450332425480421915198593614636626074272241116379854284832 : Int) * 259814196183523175001313666025512444926017827828165598686234027224796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH3)) = q11EdgeS000G032082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 2 3 q11EdgeS000G032082F04LogH3 q11EdgeS000G032082F04LogH2 q11EdgeS000G032082F04LogH3_exact hBridge32
theorem q11EdgeS000G032082F04LogH1_exact : hsum (q11EdgeS000G032082F04LogY ^ 2) 1 5 = q11EdgeS000G032082F04LogH1 := by
  have hBridge1 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt2 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge6 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge8 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogH1 = N3.frac (80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377) (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F04LogH2 = N3.frac (52768870794356450332425480421915198593614636626074272241116379854284832) (259814196183523175001313666025512444926017827828165598686234027224796875) := rfl
  have hInt19 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259814196183523175001313666025512444926017827828165598686234027224796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19653368462293640470561 : Int) * (52768870794356450332425480421915198593614636626074272241116379854284832 : Int) * (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) = (1037086061060653024600587790828045660625770325780344956241936194202830706626145402680604830752 : Int) * 920297079763990430933025 * 259814196183523175001313666025512444926017827828165598686234027224796875 := rfl
  have hBridge23 : ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH2) = N3.frac (1037086061060653024600587790828045660625770325780344956241936194202830706626145402680604830752) (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 + (1037086061060653024600587790828045660625770325780344956241936194202830706626145402680604830752 : Int) * 3) * (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) = (80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377 : Int) * 3 * 239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH2)) = N3.frac (80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377) (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377 : Int) * 239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 = (80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377 : Int) * 239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH2)) = q11EdgeS000G032082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 1 4 q11EdgeS000G032082F04LogH2 q11EdgeS000G032082F04LogH1 q11EdgeS000G032082F04LogH2_exact hBridge32
theorem q11EdgeS000G032082F04LogH0_exact : hsum (q11EdgeS000G032082F04LogY ^ 2) 0 6 = q11EdgeS000G032082F04LogH0 := by
  have hBridge1 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt2 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge6 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge8 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F04LogH0 = N3.frac (221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372) (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F04LogH1 = N3.frac (80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377) (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875) := rfl
  have hInt19 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19653368462293640470561 : Int) * (80739168070702281553694640385631789384249405347453392221719069002957703268344778551121389596377 : Int) * (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) = (1586796619432565893783811289406570531819974255735966090533260305961731994800416922807479741456389265897486352140757497 : Int) * 920297079763990430933025 * 239106246028924885587282157784411231170870905065019141796431398426264617685155899445322354296875 := rfl
  have hBridge23 : ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH1) = N3.frac (1586796619432565893783811289406570531819974255735966090533260305961731994800416922807479741456389265897486352140757497) (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 + (1586796619432565893783811289406570531819974255735966090533260305961731994800416922807479741456389265897486352140757497 : Int) * 1) * (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) = (221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372 : Int) * 1 * 220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH1)) = N3.frac (221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372) (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372 : Int) * 220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 = (221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372 : Int) * 220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F04LogY ^ 2) * q11EdgeS000G032082F04LogH1)) = q11EdgeS000G032082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 0 5 q11EdgeS000G032082F04LogH1 q11EdgeS000G032082F04LogH0 q11EdgeS000G032082F04LogH1_exact hBridge32
theorem q11EdgeS000G032082F04LogP0_exact : (q11EdgeS000G032082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F04LogP0 := by
  have hBridge1 : q11EdgeS000G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082F04LogP1_exact : (q11EdgeS000G032082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F04LogP1 := by
  have hBridge1 : q11EdgeS000G032082F04LogP1 = N3.frac (19653368462293640470561) (920297079763990430933025) := rfl
  have hBridge2 : q11EdgeS000G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt4 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge8 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge10 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19653368462293640470561 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 1 * 920297079763990430933025 := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogP0 * (q11EdgeS000G032082F04LogY ^ 2)) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19653368462293640470561 : Int) * 920297079763990430933025 = (19653368462293640470561 : Int) * 920297079763990430933025 := rfl
  have hBridge19 : (q11EdgeS000G032082F04LogP0 * (q11EdgeS000G032082F04LogY ^ 2)) = q11EdgeS000G032082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 0 q11EdgeS000G032082F04LogP0 q11EdgeS000G032082F04LogP1 q11EdgeS000G032082F04LogP0_exact hBridge19
theorem q11EdgeS000G032082F04LogP2_exact : (q11EdgeS000G032082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F04LogP2 := by
  have hBridge1 : q11EdgeS000G032082F04LogP2 = N3.frac (386254891914678294170667018420315285507654721) (846946715022128565526909682825179242772035650625) := rfl
  have hBridge2 : q11EdgeS000G032082F04LogP1 = N3.frac (19653368462293640470561) (920297079763990430933025) := rfl
  have hBridge3 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt4 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge8 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge10 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge9.trans hBridge8
  have hInt11 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846946715022128565526909682825179242772035650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19653368462293640470561 : Int) * (19653368462293640470561 : Int) * (846946715022128565526909682825179242772035650625 : Int) = (386254891914678294170667018420315285507654721 : Int) * 920297079763990430933025 * 920297079763990430933025 := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogP1 * (q11EdgeS000G032082F04LogY ^ 2)) = N3.frac (386254891914678294170667018420315285507654721) (846946715022128565526909682825179242772035650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846946715022128565526909682825179242772035650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846946715022128565526909682825179242772035650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386254891914678294170667018420315285507654721 : Int) * 846946715022128565526909682825179242772035650625 = (386254891914678294170667018420315285507654721 : Int) * 846946715022128565526909682825179242772035650625 := rfl
  have hBridge19 : (q11EdgeS000G032082F04LogP1 * (q11EdgeS000G032082F04LogY ^ 2)) = q11EdgeS000G032082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 1 q11EdgeS000G032082F04LogP1 q11EdgeS000G032082F04LogP2 q11EdgeS000G032082F04LogP1_exact hBridge19
theorem q11EdgeS000G032082F04LogP3_exact : (q11EdgeS000G032082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F04LogP3 := by
  have hBridge1 : q11EdgeS000G032082F04LogP3 = N3.frac (7591209711162577249748059953888604938824851188605257898041953168481) (779442588550569525003940998076537334778053483484496796058702081674390625) := rfl
  have hBridge2 : q11EdgeS000G032082F04LogP2 = N3.frac (386254891914678294170667018420315285507654721) (846946715022128565526909682825179242772035650625) := rfl
  have hBridge3 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt4 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge8 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge10 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge9.trans hBridge8
  have hInt11 : (846946715022128565526909682825179242772035650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779442588550569525003940998076537334778053483484496796058702081674390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386254891914678294170667018420315285507654721 : Int) * (19653368462293640470561 : Int) * (779442588550569525003940998076537334778053483484496796058702081674390625 : Int) = (7591209711162577249748059953888604938824851188605257898041953168481 : Int) * 846946715022128565526909682825179242772035650625 * 920297079763990430933025 := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogP2 * (q11EdgeS000G032082F04LogY ^ 2)) = N3.frac (7591209711162577249748059953888604938824851188605257898041953168481) (779442588550569525003940998076537334778053483484496796058702081674390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779442588550569525003940998076537334778053483484496796058702081674390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779442588550569525003940998076537334778053483484496796058702081674390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7591209711162577249748059953888604938824851188605257898041953168481 : Int) * 779442588550569525003940998076537334778053483484496796058702081674390625 = (7591209711162577249748059953888604938824851188605257898041953168481 : Int) * 779442588550569525003940998076537334778053483484496796058702081674390625 := rfl
  have hBridge19 : (q11EdgeS000G032082F04LogP2 * (q11EdgeS000G032082F04LogY ^ 2)) = q11EdgeS000G032082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 2 q11EdgeS000G032082F04LogP2 q11EdgeS000G032082F04LogP3 q11EdgeS000G032082F04LogP2_exact hBridge19
theorem q11EdgeS000G032082F04LogP4_exact : (q11EdgeS000G032082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F04LogP4 := by
  have hBridge1 : q11EdgeS000G032082F04LogP4 = N3.frac (149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841) (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625) := rfl
  have hBridge2 : q11EdgeS000G032082F04LogP3 = N3.frac (7591209711162577249748059953888604938824851188605257898041953168481) (779442588550569525003940998076537334778053483484496796058702081674390625) := rfl
  have hBridge3 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt4 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge8 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge10 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge9.trans hBridge8
  have hInt11 : (779442588550569525003940998076537334778053483484496796058702081674390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7591209711162577249748059953888604938824851188605257898041953168481 : Int) * (19653368462293640470561 : Int) * (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 : Int) = (149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841 : Int) * 779442588550569525003940998076537334778053483484496796058702081674390625 * 920297079763990430933025 := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogP3 * (q11EdgeS000G032082F04LogY ^ 2)) = N3.frac (149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841) (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841 : Int) * 717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 = (149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841 : Int) * 717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 := rfl
  have hBridge19 : (q11EdgeS000G032082F04LogP3 * (q11EdgeS000G032082F04LogY ^ 2)) = q11EdgeS000G032082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 3 q11EdgeS000G032082F04LogP3 q11EdgeS000G032082F04LogP4 q11EdgeS000G032082F04LogP3_exact hBridge19
theorem q11EdgeS000G032082F04LogP5_exact : (q11EdgeS000G032082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F04LogP5 := by
  have hBridge1 : q11EdgeS000G032082F04LogP5 = N3.frac (2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801) (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625) := rfl
  have hBridge2 : q11EdgeS000G032082F04LogP4 = N3.frac (149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841) (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625) := rfl
  have hBridge3 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt4 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge8 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge10 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge9.trans hBridge8
  have hInt11 : (717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149192841528019811466550231021429016109434459607990147262136982044765258735134285753587841 : Int) * (19653368462293640470561 : Int) * (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 : Int) = (2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801 : Int) * 717318738086774656761846473353233693512612715195057425389294195278793853055467698335967062890625 * 920297079763990430933025 := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogP4 * (q11EdgeS000G032082F04LogY ^ 2)) = N3.frac (2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801) (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801 : Int) * 660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 = (2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801 : Int) * 660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 := rfl
  have hBridge19 : (q11EdgeS000G032082F04LogP4 * (q11EdgeS000G032082F04LogY ^ 2)) = q11EdgeS000G032082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 4 q11EdgeS000G032082F04LogP4 q11EdgeS000G032082F04LogP5 q11EdgeS000G032082F04LogP4_exact hBridge19
theorem q11EdgeS000G032082F04LogP6_exact : (q11EdgeS000G032082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F04LogP6 := by
  have hBridge1 : q11EdgeS000G032082F04LogP6 = N3.frac (57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361) (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625) := rfl
  have hBridge2 : q11EdgeS000G032082F04LogP5 = N3.frac (2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801) (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625) := rfl
  have hBridge3 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hInt4 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge8 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge10 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge9.trans hBridge8
  have hInt11 : (660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2932141886486757508178504718000935384725324825080720027599297584079955397444423461506228924988278714125288048801 : Int) * (19653368462293640470561 : Int) * (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 : Int) = (57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361 : Int) * 660146339921249416976403571009430722240381088649860329417972820679457817581498049984643864068334994067936305572275390625 * 920297079763990430933025 := rfl
  have hBridge15 : (q11EdgeS000G032082F04LogP5 * (q11EdgeS000G032082F04LogY ^ 2)) = N3.frac (57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361) (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361 : Int) * 607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 = (57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361 : Int) * 607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 := rfl
  have hBridge19 : (q11EdgeS000G032082F04LogP5 * (q11EdgeS000G032082F04LogY ^ 2)) = q11EdgeS000G032082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04LogY ^ 2) 5 q11EdgeS000G032082F04LogP5 q11EdgeS000G032082F04LogP6 q11EdgeS000G032082F04LogP5_exact hBridge19
def q11EdgeS000G032082F04LogPositive : QI := ⟨((4249068550179 : Rat) / 1099511627776), ((1062267137561 : Rat) / 274877906944)⟩
theorem q11EdgeS000G032082F04LogPositive_exact : logPos q11EdgeS000G032082F04LogArgument q11EdgeS000G032082F04LogK = q11EdgeS000G032082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082F04LogArgument q11EdgeS000G032082F04LogK q11EdgeS000G032082F04LogDown q11EdgeS000G032082F04LogUp q11EdgeS000G032082F04LogY q11EdgeS000G032082F04LogH0 q11EdgeS000G032082F04LogP6 q11EdgeS000G032082F04LogPositive
    q11EdgeS000G032082F04LogDown_exact q11EdgeS000G032082F04LogUp_exact q11EdgeS000G032082F04LogY_exact q11EdgeS000G032082F04LogH0_exact q11EdgeS000G032082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F04LogDown = N3.frac (409565341807) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082F04LogUp = N3.frac (819130683615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082F04LogY = N3.frac (-140190472081) (959321155695) := rfl
  have hBridge7 : q11EdgeS000G032082F04LogH0 = N3.frac (221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372) (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875) := rfl
  have hBridge8 : q11EdgeS000G032082F04LogP6 = N3.frac (57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361) (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409565341807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409565341806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959321155695 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959321155694 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140190472081 : Int) * 1 < (0 : Int) * 959321155695 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140190472080 rfl
  have hBridge16 : q11EdgeS000G032082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082F04LogY) = N3.frac (140190472081) (959321155695) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140190472081) (959321155695))
  have hInt18 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140190472081 : Int) * (221635576593182371552585001625883477945280337139022742563190867199114337855299766917688767764234720621876254876232554372 : Int) * (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 : Int) = (-31071196112542870354084036293812757321847002349406435206929059646351617249030203391960054622299240391671978067063320024151180488132 : Int) * 959321155695 * 220048779973749805658801190336476907413460362883286776472657606893152605860499349994881288022778331355978768524091796875 := rfl
  have hBridge22 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0) = N3.frac (-31071196112542870354084036293812757321847002349406435206929059646351617249030203391960054622299240391671978067063320024151180488132) (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31071196112542870354084036293812757321847002349406435206929059646351617249030203391960054622299240391671978067063320024151180488132 : Int) * (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 : Int) = (-62142392225085740708168072587625514643694004698812870413858119292703234498060406783920109244598480783343956134126640048302360976264 : Int) * 1 * 211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) = N3.frac (-62142392225085740708168072587625514643694004698812870413858119292703234498060406783920109244598480783343956134126640048302360976264) (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582817100103589146193834057132696981584157553865071500674608642849459567300968642673085860420732798461633496907430404926250773921387267939885766624755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140190472081 : Int) * (57626464878849019515176721412874423108039688723555989548042082356022743344243216021292862852998838131221997387996259894221595171847361 : Int) * (582817100103589146193834057132696981584157553865071500674608642849459567300968642673085860420732798461633496907430404926250773921387267939885766624755859375 : Int) = (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241 : Int) * 959321155695 * 607530748846412415189131765343223776474122505112019925821144634722210463678383461080465128458268528627555252350584830522781827643583965087890625 := rfl
  have hBridge32 : ((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) = N3.frac (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241) (582817100103589146193834057132696981584157553865071500674608642849459567300968642673085860420732798461633496907430404926250773921387267939885766624755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959321155695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140190472081 : Int) * (-140190472081 : Int) * (920297079763990430933025 : Int) = (19653368462293640470561 : Int) * 959321155695 * 959321155695 := rfl
  have hBridge37 : (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) = N3.frac (19653368462293640470561) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082F04LogY ^ 2) = (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogY) := pow_two q11EdgeS000G032082F04LogY
  have hBridge39 : (q11EdgeS000G032082F04LogY ^ 2) = N3.frac (19653368462293640470561) (920297079763990430933025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920297079763990430933025 - (19653368462293640470561 : Int) * 1) * (920297079763990430933025 : Int) = (900643711301696790462464 : Int) * 1 * 920297079763990430933025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2)) = N3.frac (900643711301696790462464) (920297079763990430933025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (582817100103589146193834057132696981584157553865071500674608642849459567300968642673085860420732798461633496907430404926250773921387267939885766624755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920297079763990430933025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (570370772209776023338959925989895083522078276035172614613548318099935613790605931370725670142986188411709932114146918784499542232580942237741875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900643711301696790462464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241 : Int) * 920297079763990430933025 * (570370772209776023338959925989895083522078276035172614613548318099935613790605931370725670142986188411709932114146918784499542232580942237741875200000000000 : Int) = (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241 : Int) * 582817100103589146193834057132696981584157553865071500674608642849459567300968642673085860420732798461633496907430404926250773921387267939885766624755859375 * (900643711301696790462464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))) = N3.frac (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241) (570370772209776023338959925989895083522078276035172614613548318099935613790605931370725670142986188411709932114146918784499542232580942237741875200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570370772209776023338959925989895083522078276035172614613548318099935613790605931370725670142986188411709932114146918784499542232580942237741875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241 : Int) * (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) = (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241 : Int) * 1 * 570370772209776023338959925989895083522078276035172614613548318099935613790605931370725670142986188411709932114146918784499542232580942237741875200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2)))) = N3.frac (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241) (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G032082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G032082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G032082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819130683615 : Int) * 549755813888 - (409565341807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G032082F04LogUp - q11EdgeS000G032082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819130683614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409565341807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819130683614 : Int) = (1 : Int) * 1099511627776 * (409565341807 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082F04LogUp - q11EdgeS000G032082F04LogDown) / q11EdgeS000G032082F04LogDown) = N3.frac (1) (819130683614) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (57037077220977602333895992598989508352207827603517261461354831809993561379060593137072567014298618841170993211414691878449954223258094223774187520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62142392225085740708168072587625514643694004698812870413858119292703234498060406783920109244598480783343956134126640048302360976264 : Int) * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 - (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241 : Int) * 211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125) * (57037077220977602333895992598989508352207827603517261461354831809993561379060593137072567014298618841170993211414691878449954223258094223774187520000000000 : Int) = (-16790446430445814990311863792984852001207715982833638406175125213206933595695961206391084502329695091104560185322077033532825037065158988721895789618891997 : Int) * 211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) = N3.frac (-16790446430445814990311863792984852001207715982833638406175125213206933595695961206391084502329695091104560185322077033532825037065158988721895789618891997) (57037077220977602333895992598989508352207827603517261461354831809993561379060593137072567014298618841170993211414691878449954223258094223774187520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (57037077220977602333895992598989508352207827603517261461354831809993561379060593137072567014298618841170993211414691878449954223258094223774187520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16790446430445814990311863792984852001207715982833638406175125213206933595695961206391084502329695091104560185322077033532825037065158988721895789618891997 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 57037077220977602333895992598989508352207827603517261461354831809993561379060593137072567014298618841170993211414691878449954223258094223774187520000000000) * (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 : Int) = (10762699665437364234938791330040960787106114864056325968195056546703808058978009724667935814413125989122760684079920630731979641107799364400817540817487149098880823 : Int) * 57037077220977602333895992598989508352207827603517261461354831809993561379060593137072567014298618841170993211414691878449954223258094223774187520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) + ((q11EdgeS000G032082F04LogK : Rat) * L2.lo)) = N3.frac (10762699665437364234938791330040960787106114864056325968195056546703808058978009724667935814413125989122760684079920630731979641107799364400817540817487149098880823) (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62142392225085740708168072587625514643694004698812870413858119292703234498060406783920109244598480783343956134126640048302360976264 : Int) * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 + (8078681315725010517756606319012686686686619228639606479775121354745109103002157147706708991317895624160515639234944597233292551166151859464028241 : Int) * 211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125) * (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) = (-83952232136071712320109297929411047368013206540794953573596413106484425268989587825951108216235057472887009678289353889194235990859209841277175229166403503 : Int) * 211097449913692435327382808761830692734560308520268752805861031012772156236095066386885809560341870321221208668414632028394189453125 * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) = N3.frac (-83952232136071712320109297929411047368013206540794953573596413106484425268989587825951108216235057472887009678289353889194235990859209841277175229166403503) (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819130683614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-83952232136071712320109297929411047368013206540794953573596413106484425268989587825951108216235057472887009678289353889194235990859209841277175229166403503 : Int) * 819130683614 + (1 : Int) * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000) * (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) = (-83952232135723556168948348028994904948721807470695512421327270919054582824706439728927070802521666073713319129191452536485461890610956201431696829166403503 : Int) * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 * 819130683614 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) + ((q11EdgeS000G032082F04LogUp - q11EdgeS000G032082F04LogDown) / q11EdgeS000G032082F04LogDown)) = N3.frac (-83952232135723556168948348028994904948721807470695512421327270919054582824706439728927070802521666073713319129191452536485461890610956201431696829166403503) (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-83952232135723556168948348028994904948721807470695512421327270919054582824706439728927070802521666073713319129191452536485461890610956201431696829166403503 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000) * (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 : Int) = (10762699665598550941816936674304229177021482561531349062532113089429253400751584053352781112757839145137620633375310193196958089262655609503662079348989095473033417 : Int) * 285185386104888011669479962994947541761039138017586307306774159049967806895302965685362835071493094205854966057073459392249771116290471118870937600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) + ((q11EdgeS000G032082F04LogUp - q11EdgeS000G032082F04LogDown) / q11EdgeS000G032082F04LogDown)) + ((q11EdgeS000G032082F04LogK : Rat) * L2.hi)) = N3.frac (10762699665598550941816936674304229177021482561531349062532113089429253400751584053352781112757839145137620633375310193196958089262655609503662079348989095473033417) (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249068550179 : Int) * 2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 ≤ (10762699665437364234938791330040960787106114864056325968195056546703808058978009724667935814413125989122760684079920630731979641107799364400817540817487149098880823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1680201366101638954564074521004895793075983961717252367780096135391650842153119055062683498721572413956670522937476958671121189082499222588521031672065276560539648 rfl
  have hInt115 : (10762699665437364234938791330040960787106114864056325968195056546703808058978009724667935814413125989122760684079920630731979641107799364400817540817487149098880823 : Int) * 1099511627776 < ((4249068550179 : Int)+1) * 2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104812170078908034395690742617638794434163870485738914512620261580691022058823969208437937523477334147381879963631043206317981975024909431702968327934723439460351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) + ((q11EdgeS000G032082F04LogK : Rat) * L2.lo))) = N3.frac (4249068550179) 1099511627776 := root129_rdn_cert (4249068550179 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249068550244 : Int)-1) * 2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 < (10762699665598550941816936674304229177021482561531349062532113089429253400751584053352781112757839145137620633375310193196958089262655609503662079348989095473033417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665993505989194411961228530975282120758290258455257189651545917141132486589468787446832112739296629739918815175449362019428013708781861937442743628845038113390591 rfl
  have hInt119 : (10762699665598550941816936674304229177021482561531349062532113089429253400751584053352781112757839145137620633375310193196958089262655609503662079348989095473033417 : Int) * 1099511627776 ≤ (4249068550244 : Int) * 2785013536180546988959765263622534587510147832202991282292716396972341864211943024271121436245049748104052402901108001877439171057524132020224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2119020030191352576998536732647252466751857573747734092641170479831209377622474236824289323505753118364133587725658639858011157348742270082781256371154961886609408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) + ((q11EdgeS000G032082F04LogUp - q11EdgeS000G032082F04LogDown) / q11EdgeS000G032082F04LogDown)) + ((q11EdgeS000G032082F04LogK : Rat) * L2.hi))) = N3.frac (4249068550244) 1099511627776 := root129_rup_cert (4249068550244 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082F04LogPositive.lo = N3.frac (4249068550179) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G032082F04LogPositive.hi = N3.frac (1062267137561) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249068550179 : Int) * 1099511627776 = (4249068550179 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) + ((q11EdgeS000G032082F04LogK : Rat) * L2.lo))) = q11EdgeS000G032082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249068550244 : Int) * 274877906944 = (1062267137561 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082F04LogY * q11EdgeS000G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F04LogY) * q11EdgeS000G032082F04LogP6) / ((1 : Rat) - (q11EdgeS000G032082F04LogY ^ 2))))) + ((q11EdgeS000G032082F04LogUp - q11EdgeS000G032082F04LogDown) / q11EdgeS000G032082F04LogDown)) + ((q11EdgeS000G032082F04LogK : Rat) * L2.hi))) = q11EdgeS000G032082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082F04LogValue : QI := ⟨((4249068550179 : Rat) / 1099511627776), ((1062267137561 : Rat) / 274877906944)⟩
theorem q11EdgeS000G032082F04LogValue_exact : logI q11EdgeS000G032082F04LogArgument = q11EdgeS000G032082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082F04LogArgument q11EdgeS000G032082F04LogK q11EdgeS000G032082F04LogPositive q11EdgeS000G032082F04LogValue q11EdgeS000G032082F04LogK_exact q11EdgeS000G032082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F04LogArgument = N3.frac (1085458666102525258703989750255441) (22765644434153587466271376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22765644434153587466271376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22765644434153587466271376562499 rfl
  have hInt7 : (0 : Int) * 22765644434153587466271376562500 < (1085458666102525258703989750255441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085458666102525258703989750255440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F04LogPositive.lo = N3.frac (4249068550179) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G032082F04LogPositive.hi = N3.frac (1062267137561) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G032082F04LogValue.lo = N3.frac (4249068550179) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G032082F04LogValue.hi = N3.frac (1062267137561) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249068550179 : Int) * 1099511627776 = (4249068550179 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G032082F04LogPositive.lo = q11EdgeS000G032082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1062267137561 : Int) * 274877906944 = (1062267137561 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G032082F04LogPositive.hi = q11EdgeS000G032082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082F04AtanMagnitude : Rat := ((32945174847327521 : Rat) / 272250585937500)
def q11EdgeS000G032082F04AtanReduced : Rat := ((272250585937500 : Rat) / 32945174847327521)
def q11EdgeS000G032082F04AtanRatio : Rat := ((272250585937500 : Rat) / 32945174847327521)
def q11EdgeS000G032082F04AtanDown : Rat := ((4543042893 : Rat) / 549755813888)
def q11EdgeS000G032082F04AtanUp : Rat := ((9086085787 : Rat) / 1099511627776)
def q11EdgeS000G032082F04AtanIndex : Nat := 0
theorem q11EdgeS000G032082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082F04AtanArgument = q11EdgeS000G032082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082F04AtanArgument = N3.frac (32945174847327521) (272250585937500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (0 : Int) * 272250585937500 ≤ (32945174847327521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32945174847327521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082F04AtanMagnitude = N3.frac (32945174847327521) (272250585937500) := rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32945174847327521 : Int) * 272250585937500 = (32945174847327521 : Int) * 272250585937500 := rfl
  have hBridge11 : q11EdgeS000G032082F04AtanArgument = q11EdgeS000G032082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082F04AtanMagnitude = q11EdgeS000G032082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G032082F04AtanMagnitude = N3.frac (32945174847327521) (272250585937500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (1 : Int) * 272250585937500 < (32945174847327521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32672924261390020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 272250585937500 * (32945174847327521 : Int) = (272250585937500 : Int) * 1 * (32945174847327521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082F04AtanMagnitude) = N3.frac (272250585937500) (32945174847327521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082F04AtanReduced = N3.frac (272250585937500) (32945174847327521) := rfl
  have hInt14 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272250585937500 : Int) * 32945174847327521 = (272250585937500 : Int) * 32945174847327521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082F04AtanMagnitude) = q11EdgeS000G032082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082F04AtanIndex_exact : atIdx q11EdgeS000G032082F04AtanReduced = q11EdgeS000G032082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G032082F04AtanReduced = N3.frac (272250585937500) (32945174847327521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32945174847327521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32945174847327520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (272250585937500 : Int) * 8 < (1 : Int) * 32945174847327521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30767170159827520 rfl
  have hBridge13 : q11EdgeS000G032082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082F04AtanIndex]
theorem q11EdgeS000G032082F04AtanRatio_exact : (q11EdgeS000G032082F04AtanReduced - (q11EdgeS000G032082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082F04AtanReduced * ((q11EdgeS000G032082F04AtanIndex : Rat) / 4)) = q11EdgeS000G032082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G032082F04AtanReduced = N3.frac (272250585937500) (32945174847327521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((272250585937500 : Int) * 1 - (0 : Int) * 32945174847327521) * (32945174847327521 : Int) = (272250585937500 : Int) * 32945174847327521 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082F04AtanReduced - ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (272250585937500) (32945174847327521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272250585937500 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32945174847327521 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082F04AtanReduced * ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082F04AtanReduced * ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (272250585937500 : Int) * 1 * (32945174847327521 : Int) = (272250585937500 : Int) * 32945174847327521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F04AtanReduced - ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F04AtanReduced * ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (272250585937500) (32945174847327521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082F04AtanRatio = N3.frac (272250585937500) (32945174847327521) := rfl
  have hInt35 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32945174847327521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (272250585937500 : Int) * 32945174847327521 = (272250585937500 : Int) * 32945174847327521 := rfl
  have hBridge38 : ((q11EdgeS000G032082F04AtanReduced - ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F04AtanReduced * ((q11EdgeS000G032082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082F04AtanDown_exact : rdn q11EdgeS000G032082F04AtanRatio = q11EdgeS000G032082F04AtanDown := by
  have hBridge1 : q11EdgeS000G032082F04AtanRatio = N3.frac (272250585937500) (32945174847327521) := rfl
  have hInt2 : 0 < (32945174847327521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9086085786 : Int) * 32945174847327521 ≤ (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523091355283494 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 < ((9086085786 : Int)+1) * 32945174847327521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23422083492044026 rfl
  have hBridge5 : (rdn q11EdgeS000G032082F04AtanRatio) = N3.frac (9086085786) 1099511627776 := root129_rdn_cert (9086085786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9086085786 : Int) * 549755813888 = (4543042893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082F04AtanRatio) = q11EdgeS000G032082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082F04AtanUp_exact : rup q11EdgeS000G032082F04AtanRatio = q11EdgeS000G032082F04AtanUp := by
  have hBridge1 : q11EdgeS000G032082F04AtanRatio = N3.frac (272250585937500) (32945174847327521) := rfl
  have hInt2 : 0 < (32945174847327521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9086085787 : Int)-1) * 32945174847327521 < (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9523091355283493 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 ≤ (9086085787 : Int) * 32945174847327521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23422083492044027 rfl
  have hBridge5 : (rup q11EdgeS000G032082F04AtanRatio) = N3.frac (9086085787) 1099511627776 := root129_rup_cert (9086085787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F04AtanUp = N3.frac (9086085787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9086085787 : Int) * 1099511627776 = (9086085787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082F04AtanRatio) = q11EdgeS000G032082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082F04AtanH0 : Rat := ((970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G032082F04AtanH1 : Rat := ((3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G032082F04AtanH2 : Rat := ((2125634190601964945734487719795927440487017724787251705260544850480087093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G032082F04AtanH3 : Rat := ((1004729010570125832276832598232421257744768236535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G032082F04AtanH4 : Rat := ((3324360250791681490156943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G032082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F04AtanP1 : Rat := ((20639238727637809449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082F04AtanP2 : Rat := ((425978175256424383489901463739233683601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082F04AtanP3 : Rat := ((8791865251880880196518199173564636821532438131346794145849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082F04AtanP4 : Rat := ((181457405794793006874810177355110931258026000944250982102484455496303376327201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082F04AtanP5 : Rat := ((3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082F04AtanP6 : Rat := ((77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082F04AtanH6_exact : hsum (-q11EdgeS000G032082F04AtanDown ^ 2) 6 0 = q11EdgeS000G032082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge8 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (-20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082F04AtanH5_exact : hsum (-q11EdgeS000G032082F04AtanDown ^ 2) 5 1 = q11EdgeS000G032082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge8 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (-20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-20639238727637809449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH6)) = q11EdgeS000G032082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F04AtanDown ^ 2) 5 0 q11EdgeS000G032082F04AtanH6 q11EdgeS000G032082F04AtanH5 q11EdgeS000G032082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_adee96dfb19c2b75 : q11EdgeS000G032082F04AtanH4 = N3.frac (3324360250791681490156943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanH4_exact : hsum (-q11EdgeS000G032082F04AtanDown ^ 2) 4 2 = q11EdgeS000G032082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge8 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (-20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F04AtanH4 = N3.frac (3324360250791681490156943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_adee96dfb19c2b75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20639238727637809449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-20639238727637809449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH5) = N3.frac (-20639238727637809449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-20639238727637809449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324360250791681490156943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH5)) = N3.frac (3324360250791681490156943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324360250791681490156943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324360250791681490156943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH5)) = q11EdgeS000G032082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F04AtanDown ^ 2) 4 1 q11EdgeS000G032082F04AtanH5 q11EdgeS000G032082F04AtanH4 q11EdgeS000G032082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da5ca65852d495f9 : q11EdgeS000G032082F04AtanH3 = N3.frac (1004729010570125832276832598232421257744768236535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanH3_exact : hsum (-q11EdgeS000G032082F04AtanDown ^ 2) 3 3 = q11EdgeS000G032082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge8 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (-20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F04AtanH3 = N3.frac (1004729010570125832276832598232421257744768236535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da5ca65852d495f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F04AtanH4 = N3.frac (3324360250791681490156943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_adee96dfb19c2b75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20639238727637809449 : Int) * (3324360250791681490156943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-7623584981417712600103465717616895526483823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH4) = N3.frac (-7623584981417712600103465717616895526483823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-7623584981417712600103465717616895526483823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004729010570125832276832598232421257744768236535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH4)) = N3.frac (1004729010570125832276832598232421257744768236535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004729010570125832276832598232421257744768236535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004729010570125832276832598232421257744768236535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH4)) = q11EdgeS000G032082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F04AtanDown ^ 2) 3 2 q11EdgeS000G032082F04AtanH4 q11EdgeS000G032082F04AtanH3 q11EdgeS000G032082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ccebbf0127e22f0b : q11EdgeS000G032082F04AtanH2 = N3.frac (2125634190601964945734487719795927440487017724787251705260544850480087093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanH2_exact : hsum (-q11EdgeS000G032082F04AtanDown ^ 2) 2 4 = q11EdgeS000G032082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge8 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (-20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F04AtanH2 = N3.frac (2125634190601964945734487719795927440487017724787251705260544850480087093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ccebbf0127e22f0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F04AtanH3 = N3.frac (1004729010570125832276832598232421257744768236535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da5ca65852d495f9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-20639238727637809449 : Int) * (1004729010570125832276832598232421257744768236535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-20736841905740159083417157079279773584767728245470745902522090019215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH3) = N3.frac (-20736841905740159083417157079279773584767728245470745902522090019215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-20736841905740159083417157079279773584767728245470745902522090019215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125634190601964945734487719795927440487017724787251705260544850480087093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH3)) = N3.frac (2125634190601964945734487719795927440487017724787251705260544850480087093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125634190601964945734487719795927440487017724787251705260544850480087093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125634190601964945734487719795927440487017724787251705260544850480087093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH3)) = q11EdgeS000G032082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F04AtanDown ^ 2) 2 3 q11EdgeS000G032082F04AtanH3 q11EdgeS000G032082F04AtanH2 q11EdgeS000G032082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b32e1e13d8204844 : q11EdgeS000G032082F04AtanH1 = N3.frac (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanH1_exact : hsum (-q11EdgeS000G032082F04AtanDown ^ 2) 1 5 = q11EdgeS000G032082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge8 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (-20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F04AtanH1 = N3.frac (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b32e1e13d8204844
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F04AtanH2 = N3.frac (2125634190601964945734487719795927440487017724787251705260544850480087093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ccebbf0127e22f0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-20639238727637809449 : Int) * (2125634190601964945734487719795927440487017724787251705260544850480087093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-43871471507463123922183092646274258679441950839425478297810017555505576584702942345258341757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH2) = N3.frac (-43871471507463123922183092646274258679441950839425478297810017555505576584702942345258341757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-43871471507463123922183092646274258679441950839425478297810017555505576584702942345258341757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH2)) = N3.frac (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH2)) = q11EdgeS000G032082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F04AtanDown ^ 2) 1 4 q11EdgeS000G032082F04AtanH2 q11EdgeS000G032082F04AtanH1 q11EdgeS000G032082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_40808e8e3469c2e2 : q11EdgeS000G032082F04AtanH0 = N3.frac (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanH0_exact : hsum (-q11EdgeS000G032082F04AtanDown ^ 2) 0 6 = q11EdgeS000G032082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge8 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (-20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F04AtanH0 = N3.frac (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_40808e8e3469c2e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F04AtanH1 = N3.frac (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b32e1e13d8204844
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-20639238727637809449 : Int) * (3212192638825908789230121563516114162075685272222916553368274612961218617745037343355934551031689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-22099070237296262436899804793474231557031623150620448741647256365692305923150089084668501473793621946631162314209787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH1) = N3.frac (-22099070237296262436899804793474231557031623150620448741647256365692305923150089084668501473793621946631162314209787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-22099070237296262436899804793474231557031623150620448741647256365692305923150089084668501473793621946631162314209787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH1)) = N3.frac (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F04AtanDown ^ 2)) * q11EdgeS000G032082F04AtanH1)) = q11EdgeS000G032082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F04AtanDown ^ 2) 0 5 q11EdgeS000G032082F04AtanH1 q11EdgeS000G032082F04AtanH0 q11EdgeS000G032082F04AtanH1_exact hBridge33
theorem q11EdgeS000G032082F04AtanP0_exact : (q11EdgeS000G032082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e7878fd18920f84 : q11EdgeS000G032082F04AtanP1 = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanP1_exact : (q11EdgeS000G032082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G032082F04AtanP1 = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e7878fd18920f84
  have hBridge2 : q11EdgeS000G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge10 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20639238727637809449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04AtanP0 * (q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20639238727637809449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (20639238727637809449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F04AtanP0 * (q11EdgeS000G032082F04AtanDown ^ 2)) = q11EdgeS000G032082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04AtanDown ^ 2) 0 q11EdgeS000G032082F04AtanP0 q11EdgeS000G032082F04AtanP1 q11EdgeS000G032082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ecf0ff63695449f1 : q11EdgeS000G032082F04AtanP2 = N3.frac (425978175256424383489901463739233683601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanP2_exact : (q11EdgeS000G032082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G032082F04AtanP2 = N3.frac (425978175256424383489901463739233683601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ecf0ff63695449f1
  have hBridge2 : q11EdgeS000G032082F04AtanP1 = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e7878fd18920f84
  have hBridge3 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge10 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20639238727637809449 : Int) * (20639238727637809449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (425978175256424383489901463739233683601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04AtanP1 * (q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (425978175256424383489901463739233683601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425978175256424383489901463739233683601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (425978175256424383489901463739233683601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F04AtanP1 * (q11EdgeS000G032082F04AtanDown ^ 2)) = q11EdgeS000G032082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04AtanDown ^ 2) 1 q11EdgeS000G032082F04AtanP1 q11EdgeS000G032082F04AtanP2 q11EdgeS000G032082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f4ede04bcfba246 : q11EdgeS000G032082F04AtanP3 = N3.frac (8791865251880880196518199173564636821532438131346794145849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanP3_exact : (q11EdgeS000G032082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G032082F04AtanP3 = N3.frac (8791865251880880196518199173564636821532438131346794145849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f4ede04bcfba246
  have hBridge2 : q11EdgeS000G032082F04AtanP2 = N3.frac (425978175256424383489901463739233683601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ecf0ff63695449f1
  have hBridge3 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge10 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (425978175256424383489901463739233683601 : Int) * (20639238727637809449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8791865251880880196518199173564636821532438131346794145849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04AtanP2 * (q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (8791865251880880196518199173564636821532438131346794145849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8791865251880880196518199173564636821532438131346794145849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8791865251880880196518199173564636821532438131346794145849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F04AtanP2 * (q11EdgeS000G032082F04AtanDown ^ 2)) = q11EdgeS000G032082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04AtanDown ^ 2) 2 q11EdgeS000G032082F04AtanP2 q11EdgeS000G032082F04AtanP3 q11EdgeS000G032082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_294480cd45399c57 : q11EdgeS000G032082F04AtanP4 = N3.frac (181457405794793006874810177355110931258026000944250982102484455496303376327201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanP4_exact : (q11EdgeS000G032082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G032082F04AtanP4 = N3.frac (181457405794793006874810177355110931258026000944250982102484455496303376327201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_294480cd45399c57
  have hBridge2 : q11EdgeS000G032082F04AtanP3 = N3.frac (8791865251880880196518199173564636821532438131346794145849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f4ede04bcfba246
  have hBridge3 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge10 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8791865251880880196518199173564636821532438131346794145849 : Int) * (20639238727637809449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (181457405794793006874810177355110931258026000944250982102484455496303376327201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04AtanP3 * (q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (181457405794793006874810177355110931258026000944250982102484455496303376327201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181457405794793006874810177355110931258026000944250982102484455496303376327201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (181457405794793006874810177355110931258026000944250982102484455496303376327201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F04AtanP3 * (q11EdgeS000G032082F04AtanDown ^ 2)) = q11EdgeS000G032082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04AtanDown ^ 2) 3 q11EdgeS000G032082F04AtanP3 q11EdgeS000G032082F04AtanP4 q11EdgeS000G032082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f98a846f19bc010c : q11EdgeS000G032082F04AtanP5 = N3.frac (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanP5_exact : (q11EdgeS000G032082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G032082F04AtanP5 = N3.frac (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f98a846f19bc010c
  have hBridge2 : q11EdgeS000G032082F04AtanP4 = N3.frac (181457405794793006874810177355110931258026000944250982102484455496303376327201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_294480cd45399c57
  have hBridge3 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge10 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181457405794793006874810177355110931258026000944250982102484455496303376327201 : Int) * (20639238727637809449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04AtanP4 * (q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F04AtanP4 * (q11EdgeS000G032082F04AtanDown ^ 2)) = q11EdgeS000G032082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04AtanDown ^ 2) 4 q11EdgeS000G032082F04AtanP4 q11EdgeS000G032082F04AtanP5 q11EdgeS000G032082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62222f2c6bad543f : q11EdgeS000G032082F04AtanP6 = N3.frac (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanP6_exact : (q11EdgeS000G032082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G032082F04AtanP6 = N3.frac (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62222f2c6bad543f
  have hBridge2 : q11EdgeS000G032082F04AtanP5 = N3.frac (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f98a846f19bc010c
  have hBridge3 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4543042893 : Int) * (4543042893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (20639238727637809449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F04AtanDown ^ 2) = (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanDown) := pow_two q11EdgeS000G032082F04AtanDown
  have hBridge10 : (q11EdgeS000G032082F04AtanDown ^ 2) = N3.frac (20639238727637809449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3745142717096581290446305788025219855000140648661081878307307255407307122124384180705218713522249 : Int) * (20639238727637809449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F04AtanP5 * (q11EdgeS000G032082F04AtanDown ^ 2)) = N3.frac (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F04AtanP5 * (q11EdgeS000G032082F04AtanDown ^ 2)) = q11EdgeS000G032082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F04AtanDown ^ 2) 5 q11EdgeS000G032082F04AtanP5 q11EdgeS000G032082F04AtanP6 q11EdgeS000G032082F04AtanP5_exact hBridge19
def q11EdgeS000G032082F04AtanSeries : QI := ⟨((17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Rat) / (5005 * 2 ^ 507)), ((17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G032082F04AtanShifted : QI := ⟨((17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Rat) / (5005 * 2 ^ 507)), ((17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G032082F04AtanPositive : QI := ⟨((62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G032082F04AtanValue : QI := ⟨((1718022947211 : Rat) / 1099511627776), ((1718022947213 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a0f4775a65743d1a : q11EdgeS000G032082F04AtanSeries.lo = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eba8dc254af88fda : q11EdgeS000G032082F04AtanSeries.hi = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanSeries_exact : atser q11EdgeS000G032082F04AtanRatio = q11EdgeS000G032082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082F04AtanRatio q11EdgeS000G032082F04AtanDown q11EdgeS000G032082F04AtanUp q11EdgeS000G032082F04AtanH0 q11EdgeS000G032082F04AtanP6 q11EdgeS000G032082F04AtanSeries
    q11EdgeS000G032082F04AtanDown_exact q11EdgeS000G032082F04AtanUp_exact q11EdgeS000G032082F04AtanH0_exact q11EdgeS000G032082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F04AtanDown = N3.frac (4543042893) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082F04AtanUp = N3.frac (9086085787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082F04AtanH0 = N3.frac (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_40808e8e3469c2e2
  have hBridge7 : q11EdgeS000G032082F04AtanP6 = N3.frac (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62222f2c6bad543f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4543042893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4543042893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4543042893 : Int) * (970843333608922671528118648262745169925607744001117985449504302224248892143768119376162852018890527767528682518845736453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (4410582906968444184272392874650831240900609600090042447850847930592798021716869288971852238475031313919290337290895461556152678529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanH0) = N3.frac (4410582906968444184272392874650831240900609600090042447850847930592798021716869288971852238475031313919290337290895461556152678529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4543042893 : Int) * (77296894607230452981900762926937637742754103740114201402523104333437642006977545319573245426893432116033137483930801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (351163107696348335832594918646501913401427593243110541690103221410321381778477593674672646429592957843122296598863727186847293 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanP6) = N3.frac (351163107696348335832594918646501913401427593243110541690103221410321381778477593674672646429592957843122296598863727186847293) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (351163107696348335832594918646501913401427593243110541690103221410321381778477593674672646429592957843122296598863727186847293 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (351163107696348335832594918646501913401427593243110541690103221410321381778477593674672646429592957843122296598863727186847293 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanP6) / (13 : Rat)) = N3.frac (351163107696348335832594918646501913401427593243110541690103221410321381778477593674672646429592957843122296598863727186847293) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4410582906968444184272392874650831240900609600090042447850847930592798021716869288971852238475031313919290337290895461556152678529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (351163107696348335832594918646501913401427593243110541690103221410321381778477593674672646429592957843122296598863727186847293 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanH0) - ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanP6) / (13 : Rat))) = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4410582906968444184272392874650831240900609600090042447850847930592798021716869288971852238475031313919290337290895461556152678529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (351163107696348335832594918646501913401427593243110541690103221410321381778477593674672646429592957843122296598863727186847293 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17329219556301575405309030765054439235562234087947500874110639314620016588199396814050696481220989644140152408181558962379090224157020445244929523552616893 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanH0) + ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanP6) / (13 : Rat))) = N3.frac (17329219556301575405309030765054439235562234087947500874110639314620016588199396814050696481220989644140152408181558962379090224157020445244929523552616893) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9086085787 : Int) * 549755813888 - (4543042893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082F04AtanUp - q11EdgeS000G032082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((17329219556301575405309030765054439235562234087947500874110639314620016588199396814050696481220989644140152408181558962379090224157020445244929523552616893 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanH0) + ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F04AtanUp - q11EdgeS000G032082F04AtanDown)) = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082F04AtanSeries.lo = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0f4775a65743d1a
  have hBridge52 : q11EdgeS000G032082F04AtanSeries.hi = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eba8dc254af88fda
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanH0) - ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanP6) / (13 : Rat))) = q11EdgeS000G032082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanH0) + ((q11EdgeS000G032082F04AtanDown * q11EdgeS000G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F04AtanUp - q11EdgeS000G032082F04AtanDown)) = q11EdgeS000G032082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ba22b77a361eaf72 : q11EdgeS000G032082F04AtanShifted.lo = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1308a77f045269a : q11EdgeS000G032082F04AtanShifted.hi = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanShifted_exact : atanS q11EdgeS000G032082F04AtanReduced = q11EdgeS000G032082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082F04AtanReduced q11EdgeS000G032082F04AtanRatio q11EdgeS000G032082F04AtanIndex q11EdgeS000G032082F04AtanSeries q11EdgeS000G032082F04AtanShifted
    q11EdgeS000G032082F04AtanIndex_exact q11EdgeS000G032082F04AtanRatio_exact q11EdgeS000G032082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F04AtanSeries.lo = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0f4775a65743d1a
  have hBridge5 : q11EdgeS000G032082F04AtanSeries.hi = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eba8dc254af88fda
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082F04AtanSeries.lo) = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082F04AtanSeries.hi) = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082F04AtanShifted.lo = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba22b77a361eaf72
  have hBridge17 : q11EdgeS000G032082F04AtanShifted.hi = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1308a77f045269a
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082F04AtanSeries.lo) = q11EdgeS000G032082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082F04AtanSeries.hi) = q11EdgeS000G032082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_99273b356233663d : q11EdgeS000G032082F04AtanPositive.lo = N3.frac (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44e6c38944750463 : q11EdgeS000G032082F04AtanPositive.hi = N3.frac (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F04AtanPositive_exact : atanP q11EdgeS000G032082F04AtanMagnitude = q11EdgeS000G032082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082F04AtanMagnitude q11EdgeS000G032082F04AtanReduced q11EdgeS000G032082F04AtanShifted q11EdgeS000G032082F04AtanPositive
    q11EdgeS000G032082F04AtanReduced_exact q11EdgeS000G032082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F04AtanMagnitude = N3.frac (32945174847327521) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (1 : Int) * 272250585937500 < (32945174847327521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32672924261390020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082F04AtanShifted.lo = N3.frac (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba22b77a361eaf72
  have hBridge24 : q11EdgeS000G032082F04AtanShifted.hi = N3.frac (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1308a77f045269a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (17329219558208844874831923967943220257915114625090046492279362533620270565607231964538114319197324122391223857846467872323260164048587476284338442981081533 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F04AtanShifted.hi) = N3.frac (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (17329219556301575405309030494658846309374015496849413516304165995520769791004279712671215995273525674712405278683621211592512684952852064119859589680201283 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F04AtanShifted.lo) = N3.frac (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082F04AtanPositive.lo = N3.frac (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99273b356233663d
  have hBridge46 : q11EdgeS000G032082F04AtanPositive.hi = N3.frac (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44e6c38944750463
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F04AtanShifted.hi) = q11EdgeS000G032082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F04AtanShifted.lo) = q11EdgeS000G032082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082F04AtanValue_exact : atanI q11EdgeS000G032082F04AtanArgument = q11EdgeS000G032082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082F04AtanArgument q11EdgeS000G032082F04AtanMagnitude q11EdgeS000G032082F04AtanPositive q11EdgeS000G032082F04AtanValue
    q11EdgeS000G032082F04AtanMagnitude_exact q11EdgeS000G032082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F04AtanArgument = N3.frac (32945174847327521) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (0 : Int) * 272250585937500 ≤ (32945174847327521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32945174847327521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F04AtanPositive.lo = N3.frac (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99273b356233663d
  have hBridge10 : q11EdgeS000G032082F04AtanPositive.hi = N3.frac (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44e6c38944750463
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1718022947211 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18694395841544992010144915955775070914010823713461829514936798251401674689854443787246179403857024291019673301125963573314777023504084091643301221217971749133473697234944 rfl
  have hInt13 : (62498716643451174559046242031428487655954229503646544510874954044211424768799576288134622752259741661922508499477458000170779873131688001070094176707368203707081894889719 : Int) * 1099511627776 < ((1718022947211 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21303943983943753252101213030118810328284814568875912846791408040886288325295449150231278633474885637056957201946395204520018799279500850329133545834828250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G032082F04AtanPositive.lo) = N3.frac (1718022947211) 1099511627776 := root129_rdn_cert (1718022947211 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1718022947213 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18694396061438196330055191309490067257771372235021992390083393317438470408407565638496857649580242181895977105534445614777693156281202230854266169249543023354471207927807 rfl
  have hInt17 : (62498716643487552837397228860585311683713158725088171986238791178381664139303494576597308034024101173906015833974932343602566748011394113581179755043486145392346900756233 : Int) * 1099511627776 ≤ (1718022947213 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21303943764050548932190937676403813984524266047315749971644812974849492606742327298980600387751667746180653397537913163057102666502382711118168597803256976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G032082F04AtanPositive.hi) = N3.frac (1718022947213) 1099511627776 := root129_rup_cert (1718022947213 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082F04AtanValue.lo = N3.frac (1718022947211) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082F04AtanValue.hi = N3.frac (1718022947213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718022947211 : Int) * 1099511627776 = (1718022947211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082F04AtanPositive.lo) = q11EdgeS000G032082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718022947213 : Int) * 1099511627776 = (1718022947213 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082F04AtanPositive.hi) = q11EdgeS000G032082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082F04 : EV := ⟨⟨((3587809073889 : Rat) / 549755813888), ((7175618148003 : Rat) / 1099511627776)⟩, ⟨((4249068550179 : Rat) / 2199023255552), ((1062267137561 : Rat) / 549755813888)⟩, ⟨((1718022947211 : Rat) / 1099511627776), ((1718022947213 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082F04AtU_exact : edge q11EdgeS000G032082F04U q11EdgeS000G032082Y = q11EdgeS000G032082F04 := by
  refine q11Edge082_exact q11EdgeS000G032082F04U q11EdgeS000G032082Y q11EdgeS000G032082F04LogArgument q11EdgeS000G032082F04AtanArgument q11EdgeS000G032082F04LogValue q11EdgeS000G032082F04AtanValue q11EdgeS000G032082F04
    q11EdgeS000G032082F04LogArgument_exact q11EdgeS000G032082F04AtanArgument_exact q11EdgeS000G032082F04LogValue_exact q11EdgeS000G032082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F04U = N3.frac (32945174847327521) (4771335707551250) := rfl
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
  have hInt18 : (0 : Int) * 4771335707551250 ≤ (32945174847327521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32945174847327521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082F04LogValue.lo = N3.frac (4249068550179) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G032082F04LogValue.hi = N3.frac (1062267137561) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249068550179 : Int) * (2199023255552 : Int) = (4249068550179 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.lo) = N3.frac (4249068550179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1062267137561 : Int) * (549755813888 : Int) = (1062267137561 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.hi) = N3.frac (1062267137561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082F04AtanValue.lo = N3.frac (1718022947211) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082F04AtanValue.hi = N3.frac (1718022947213) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249068550179 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050045294627 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050045294627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32945174847327521 : Int) * (2050045294627 : Int) * (10492278180950855164887040000 : Int) = (67539100676427577532010529667 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.lo) - (1 : Rat))) = N3.frac (67539100676427577532010529667) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1718022947211 : Int) * (2098455636190171032977408 : Int) = (187093101612906152578125 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.lo) = N3.frac (187093101612906152578125) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((67539100676427577532010529667 : Int) * 2098455636190171032977408 + (187093101612906152578125 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (68474566184492108294901154667 : Int) * 10492278180950855164887040000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.lo)) = N3.frac (68474566184492108294901154667) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1062267137561 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512511323673 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.hi) - (1 : Rat)) = N3.frac (512511323673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32945174847327521 : Int) * (512511323673 : Int) * (2623069545237713791221760000 : Int) = (16884775169642253474271704633 : Int) * 4771335707551250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.hi) - (1 : Rat))) = N3.frac (16884775169642253474271704633) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1718022947213 : Int) * (2098455636190171032977408 : Int) = (187093101613123953046875 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.hi) = N3.frac (187093101613123953046875) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((16884775169642253474271704633 : Int) * 2098455636190171032977408 + (187093101613123953046875 : Int) * 2623069545237713791221760000) * (2623069545237713791221760000 : Int) = (17118641546658658415580298383 : Int) * 2623069545237713791221760000 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.hi)) = N3.frac (17118641546658658415580298383) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7175618147778 : Int) * 10492278180950855164887040000 ≤ (68474566184492108294901154667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265058040953661538112110592 rfl
  have hInt80 : (68474566184492108294901154667 : Int) * 1099511627776 < ((7175618147778 : Int)+1) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10227220139997193626774929407 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.lo))) = N3.frac (7175618147778) 1099511627776 := root129_rdn_cert (7175618147778 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2623069545237713791221760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7175618148003 : Int)-1) * 2623069545237713791221760000 < (17118641546658658415580298383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1431574947835378645187166207 rfl
  have hInt84 : (17118641546658658415580298383 : Int) * 1099511627776 ≤ (7175618148003 : Int) * 2623069545237713791221760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1191494597402335146034593792 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.hi))) = N3.frac (7175618148003) 1099511627776 := root129_rup_cert (7175618148003 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082F04.g.lo = N3.frac (3587809073889) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7175618147778 : Int) * 549755813888 = (3587809073889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.lo))) = q11EdgeS000G032082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082F04.g.hi = N3.frac (7175618148003) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7175618148003 : Int) * 1099511627776 = (7175618148003 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F04AtanValue.hi))) = q11EdgeS000G032082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082F04.l.lo = N3.frac (4249068550179) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249068550179 : Int) * 2199023255552 = (4249068550179 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.lo) = q11EdgeS000G032082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082F04.l.hi = N3.frac (1062267137561) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1062267137561 : Int) * 549755813888 = (1062267137561 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F04LogValue.hi) = q11EdgeS000G032082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082F04.a.lo = N3.frac (1718022947211) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718022947211 : Int) * 1099511627776 = (1718022947211 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082F04AtanValue.lo = q11EdgeS000G032082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082F04.a.hi = N3.frac (1718022947213) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718022947213 : Int) * 1099511627776 = (1718022947213 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082F04AtanValue.hi = q11EdgeS000G032082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082F04_exact : edge (q11EdgeS000G032082X + frequencyEdge 4) q11EdgeS000G032082Y = q11EdgeS000G032082F04 := by
  rw [q11EdgeS000G032082F04U_exact]
  exact q11EdgeS000G032082F04AtU_exact

end Li2Lean.P0.Q11Data
end
