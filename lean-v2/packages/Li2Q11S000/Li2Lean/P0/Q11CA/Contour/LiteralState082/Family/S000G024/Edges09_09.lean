/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G024.Coordinates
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
def q11EdgeS000G024082F00U : Rat := ((14532617737666283926221 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082F00LogArgument : Rat := ((211243283027482608003321042234094470971340841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082F00AtanArgument : Rat := ((14532617737666283926221 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082F00U_exact : q11EdgeS000G024082X + frequencyEdge 0 = q11EdgeS000G024082F00U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 2 + (1 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (14532617737666283926221 : Int) * 5001765973888747645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G024082X + frequencyEdge 0) = N3.frac (14532617737666283926221) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082F00U = N3.frac (14532617737666283926221) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532617737666283926221 : Int) * 5001765973888747645000 = (14532617737666283926221 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X + frequencyEdge 0) = q11EdgeS000G024082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082F00LogArgument_exact : q11EdgeS000G024082F00U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082F00LogArgument := by
  have hBridge1 : q11EdgeS000G024082F00U = N3.frac (14532617737666283926221) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532617737666283926221 : Int) * (14532617737666283926221 : Int) * (25017662857551252188479639546493046025000000 : Int) = (211196978309132700377598542234094470971340841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082F00U * q11EdgeS000G024082F00U) = N3.frac (211196978309132700377598542234094470971340841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00U ^ 2) = (q11EdgeS000G024082F00U * q11EdgeS000G024082F00U) := pow_two q11EdgeS000G024082F00U
  have hBridge8 : (q11EdgeS000G024082F00U ^ 2) = N3.frac (211196978309132700377598542234094470971340841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt10 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43037062330000000 : Int) * (43037062330000000 : Int) * (1000706514302050087539185581859721841 : Int) = (1852188733996305028900000000000000 : Int) * 1000353194777749529 * 1000353194777749529 := rfl
  have hBridge14 : (q11EdgeS000G024082Y * q11EdgeS000G024082Y) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G024082Y ^ 2) = (q11EdgeS000G024082Y * q11EdgeS000G024082Y) := pow_two q11EdgeS000G024082Y
  have hBridge16 : (q11EdgeS000G024082Y ^ 2) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := hBridge15.trans hBridge14
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211196978309132700377598542234094470971340841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (211243283027482608003321042234094470971340841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082F00U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (211243283027482608003321042234094470971340841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082F00LogArgument = N3.frac (211243283027482608003321042234094470971340841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211243283027482608003321042234094470971340841 : Int) * 25017662857551252188479639546493046025000000 = (211243283027482608003321042234094470971340841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082F00U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082F00AtanArgument_exact : q11EdgeS000G024082F00U / q11EdgeS000G024082Y = q11EdgeS000G024082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G024082F00U = N3.frac (14532617737666283926221) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532617737666283926221 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (14532617737666283926221 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082F00U / q11EdgeS000G024082Y) = N3.frac (14532617737666283926221) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082F00AtanArgument = N3.frac (14532617737666283926221) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532617737666283926221 : Int) * 215185311650000000000 = (14532617737666283926221 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082F00U / q11EdgeS000G024082Y) = q11EdgeS000G024082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082F00LogK : Int := 3
def q11EdgeS000G024082F00LogDown : Rat := ((1160502318405 : Rat) / 1099511627776)
def q11EdgeS000G024082F00LogUp : Rat := ((580251159203 : Rat) / 549755813888)
def q11EdgeS000G024082F00LogY : Rat := ((60990690629 : Rat) / 2260013946181)
theorem q11EdgeS000G024082F00LogK_exact : logRed q11EdgeS000G024082F00LogArgument = q11EdgeS000G024082F00LogK := by
  have hBridge1 : q11EdgeS000G024082F00LogArgument = N3.frac (211243283027482608003321042234094470971340841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8427393230647766720372223687947886245820761 : Int) * 211243283027482608003321042234094470971340841 + (-71158933731824519699488549675987999040470669 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082F00LogArgument.num = (211243283027482608003321042234094470971340841 : Int) ∧ q11EdgeS000G024082F00LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (8427393230647766720372223687947886245820761) (-71158933731824519699488549675987999040470669) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211243283027482608003321042234094470971340841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211243283027482608003321042234094470971340841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211243283027482608003321042234094470971340841 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25017662857551252188479639546493046025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25017662857551252188479639546493046025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25017662857551252188479639546493046025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200141302860410017507837116371944368200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211243283027482608003321042234094470971340841 : Int) * 1 * (200141302860410017507837116371944368200000000 : Int) = (211243283027482608003321042234094470971340841 : Int) * 25017662857551252188479639546493046025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082F00LogArgument / pow2z (3 : Int)) = N3.frac (211243283027482608003321042234094470971340841) (200141302860410017507837116371944368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200141302860410017507837116371944368200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200141302860410017507837116371944368199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211243283027482608003321042234094470971340841 : Int) * 3 ≤ (4 : Int) * 200141302860410017507837116371944368200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166835362359192246021385338785494059885977477 rfl
  have hBridge42 : (q11EdgeS000G024082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200141302860410017507837116371944368200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200141302860410017507837116371944368199999999 rfl
  have hInt45 : (2 : Int) * 200141302860410017507837116371944368200000000 ≤ (211243283027482608003321042234094470971340841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233447243361627788994288893958394676514022523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G024082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211243283027482608003321042234094470971340841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G024082F00LogDown_exact : rdn (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK) = q11EdgeS000G024082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogArgument = N3.frac (211243283027482608003321042234094470971340841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200141302860410017507837116371944368200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211243283027482608003321042234094470971340841 : Int) * 1 * (200141302860410017507837116371944368200000000 : Int) = (211243283027482608003321042234094470971340841 : Int) * 25017662857551252188479639546493046025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK) = N3.frac (211243283027482608003321042234094470971340841) (200141302860410017507837116371944368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200141302860410017507837116371944368200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160502318405 : Int) * 200141302860410017507837116371944368200000000 ≤ (211243283027482608003321042234094470971340841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190592262529630553970833829277591212218799616 rfl
  have hInt18 : (211243283027482608003321042234094470971340841 : Int) * 1099511627776 < ((1160502318405 : Int)+1) * 200141302860410017507837116371944368200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9549040330779463537003287094353155981200383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK)) = N3.frac (1160502318405) 1099511627776 := root129_rdn_cert (1160502318405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F00LogDown = N3.frac (1160502318405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160502318405 : Int) * 1099511627776 = (1160502318405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK)) = q11EdgeS000G024082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F00LogUp_exact : rup (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK) = q11EdgeS000G024082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogArgument = N3.frac (211243283027482608003321042234094470971340841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200141302860410017507837116371944368200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211243283027482608003321042234094470971340841 : Int) * 1 * (200141302860410017507837116371944368200000000 : Int) = (211243283027482608003321042234094470971340841 : Int) * 25017662857551252188479639546493046025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK) = N3.frac (211243283027482608003321042234094470971340841) (200141302860410017507837116371944368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200141302860410017507837116371944368200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160502318406 : Int)-1) * 200141302860410017507837116371944368200000000 < (211243283027482608003321042234094470971340841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190592262529630553970833829277591212218799615 rfl
  have hInt18 : (211243283027482608003321042234094470971340841 : Int) * 1099511627776 ≤ (1160502318406 : Int) * 200141302860410017507837116371944368200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9549040330779463537003287094353155981200384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK)) = N3.frac (1160502318406) 1099511627776 := root129_rup_cert (1160502318406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F00LogUp = N3.frac (580251159203) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160502318406 : Int) * 549755813888 = (580251159203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082F00LogArgument / pow2z q11EdgeS000G024082F00LogK)) = q11EdgeS000G024082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F00LogY_exact : logCoordinate q11EdgeS000G024082F00LogDown = q11EdgeS000G024082F00LogY := by
  have hBridge1 : q11EdgeS000G024082F00LogDown = N3.frac (1160502318405) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160502318405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60990690629 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082F00LogDown - (1 : Rat)) = N3.frac (60990690629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160502318405 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260013946181 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082F00LogDown + (1 : Rat)) = N3.frac (2260013946181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60990690629 : Int) * 1099511627776 * (2260013946181 : Int) = (60990690629 : Int) * 1099511627776 * (2260013946181 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082F00LogDown - (1 : Rat)) / (q11EdgeS000G024082F00LogDown + (1 : Rat))) = N3.frac (60990690629) (2260013946181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082F00LogDown = ((q11EdgeS000G024082F00LogDown - (1 : Rat)) / (q11EdgeS000G024082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082F00LogDown = N3.frac (60990690629) (2260013946181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt23 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60990690629 : Int) * 2260013946181 = (60990690629 : Int) * 2260013946181 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082F00LogDown = q11EdgeS000G024082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082F00LogH0 : Rat := ((1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308 : Rat) / 1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315)
def q11EdgeS000G024082F00LogH1 : Rat := ((71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273 : Rat) / 214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915)
def q11EdgeS000G024082F00LogH2 : Rat := ((8399109761457137874330270716707554676693814732893817964443559484432826217248 : Rat) / 41973701386209982812929415051278494399017739178417878061362206948671886970515)
def q11EdgeS000G024082F00LogH3 : Rat := ((234927073235404384768761914002978715433381099669469 : Rat) / 1643557967027405948864165790513639878425704677308623)
def q11EdgeS000G024082F00LogH4 : Rat := ((5110706562304490645915740 : Rat) / 45968967332393543680362849)
def q11EdgeS000G024082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F00LogP1 : Rat := ((3719864343402388415641 : Rat) / 5107663036932615964484761)
def q11EdgeS000G024082F00LogP2 : Rat := ((13837390733316482287920355214768074173440881 : Rat) / 26088221698847713474034377627200632990884201227121)
def q11EdgeS000G024082F00LogP3 : Rat := ((51473216394590610330810663448577576660226388502325829746969219721 : Rat) / 133249845670507881945807666829455537774659489455294850988451450630704403081)
def q11EdgeS000G024082F00LogP4 : Rat := ((191473382306472855445155683220367251239946369244854743293469742234113960548127202056161 : Rat) / 680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641)
def q11EdgeS000G024082F00LogP5 : Rat := ((712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201 : Rat) / 3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801)
def q11EdgeS000G024082F00LogP6 : Rat := ((2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841 : Rat) / 17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561)
theorem q11EdgeS000G024082F00LogH6_exact : hsum (q11EdgeS000G024082F00LogY ^ 2) 6 0 = q11EdgeS000G024082F00LogH6 := by
  have hBridge1 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt2 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge6 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge8 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082F00LogH5_exact : hsum (q11EdgeS000G024082F00LogY ^ 2) 5 1 = q11EdgeS000G024082F00LogH5 := by
  have hBridge1 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt2 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge6 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge8 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3719864343402388415641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5107663036932615964484761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH6)) = q11EdgeS000G024082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 5 0 q11EdgeS000G024082F00LogH6 q11EdgeS000G024082F00LogH5 q11EdgeS000G024082F00LogH6_exact hBridge32
theorem q11EdgeS000G024082F00LogH4_exact : hsum (q11EdgeS000G024082F00LogY ^ 2) 4 2 = q11EdgeS000G024082F00LogH4 := by
  have hBridge1 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt2 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge6 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge8 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogH4 = N3.frac (5110706562304490645915740) (45968967332393543680362849) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3719864343402388415641 : Int) * (1 : Int) * (5107663036932615964484761 : Int) = (338169485763853492331 : Int) * 5107663036932615964484761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH5) = N3.frac (338169485763853492331) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45968967332393543680362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5107663036932615964484761 + (338169485763853492331 : Int) * 9) * (45968967332393543680362849 : Int) = (5110706562304490645915740 : Int) * 9 * 5107663036932615964484761 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH5)) = N3.frac (5110706562304490645915740) (45968967332393543680362849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45968967332393543680362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45968967332393543680362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5110706562304490645915740 : Int) * 45968967332393543680362849 = (5110706562304490645915740 : Int) * 45968967332393543680362849 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH5)) = q11EdgeS000G024082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 4 1 q11EdgeS000G024082F00LogH5 q11EdgeS000G024082F00LogH4 q11EdgeS000G024082F00LogH5_exact hBridge32
theorem q11EdgeS000G024082F00LogH3_exact : hsum (q11EdgeS000G024082F00LogY ^ 2) 3 3 = q11EdgeS000G024082F00LogH3 := by
  have hBridge1 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt2 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge6 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge8 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogH3 = N3.frac (234927073235404384768761914002978715433381099669469) (1643557967027405948864165790513639878425704677308623) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F00LogH4 = N3.frac (5110706562304490645915740) (45968967332393543680362849) := rfl
  have hInt19 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45968967332393543680362849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234793995289629421266309398644805696917957811044089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3719864343402388415641 : Int) * (5110706562304490645915740 : Int) * (234793995289629421266309398644805696917957811044089 : Int) = (19011135110709071778930765453288359346184089340 : Int) * 5107663036932615964484761 * 45968967332393543680362849 := rfl
  have hBridge23 : ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH4) = N3.frac (19011135110709071778930765453288359346184089340) (234793995289629421266309398644805696917957811044089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234793995289629421266309398644805696917957811044089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1643557967027405948864165790513639878425704677308623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234793995289629421266309398644805696917957811044089 + (19011135110709071778930765453288359346184089340 : Int) * 7) * (1643557967027405948864165790513639878425704677308623 : Int) = (234927073235404384768761914002978715433381099669469 : Int) * 7 * 234793995289629421266309398644805696917957811044089 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH4)) = N3.frac (234927073235404384768761914002978715433381099669469) (1643557967027405948864165790513639878425704677308623) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1643557967027405948864165790513639878425704677308623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1643557967027405948864165790513639878425704677308623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234927073235404384768761914002978715433381099669469 : Int) * 1643557967027405948864165790513639878425704677308623 = (234927073235404384768761914002978715433381099669469 : Int) * 1643557967027405948864165790513639878425704677308623 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH4)) = q11EdgeS000G024082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 3 2 q11EdgeS000G024082F00LogH4 q11EdgeS000G024082F00LogH3 q11EdgeS000G024082F00LogH4_exact hBridge32
theorem q11EdgeS000G024082F00LogH2_exact : hsum (q11EdgeS000G024082F00LogY ^ 2) 2 4 = q11EdgeS000G024082F00LogH2 := by
  have hBridge1 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt2 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge6 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge8 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogH2 = N3.frac (8399109761457137874330270716707554676693814732893817964443559484432826217248) (41973701386209982812929415051278494399017739178417878061362206948671886970515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F00LogH3 = N3.frac (234927073235404384768761914002978715433381099669469) (1643557967027405948864165790513639878425704677308623) := rfl
  have hInt19 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1643557967027405948864165790513639878425704677308623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8394740277241996562585883010255698879803547835683575612272441389734377394103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3719864343402388415641 : Int) * (234927073235404384768761914002978715433381099669469 : Int) * (8394740277241996562585883010255698879803547835683575612272441389734377394103 : Int) = (873896843028262348877541290371159378053379442048470434223618939689764629 : Int) * 5107663036932615964484761 * 1643557967027405948864165790513639878425704677308623 := rfl
  have hBridge23 : ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH3) = N3.frac (873896843028262348877541290371159378053379442048470434223618939689764629) (8394740277241996562585883010255698879803547835683575612272441389734377394103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8394740277241996562585883010255698879803547835683575612272441389734377394103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41973701386209982812929415051278494399017739178417878061362206948671886970515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8394740277241996562585883010255698879803547835683575612272441389734377394103 + (873896843028262348877541290371159378053379442048470434223618939689764629 : Int) * 5) * (41973701386209982812929415051278494399017739178417878061362206948671886970515 : Int) = (8399109761457137874330270716707554676693814732893817964443559484432826217248 : Int) * 5 * 8394740277241996562585883010255698879803547835683575612272441389734377394103 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH3)) = N3.frac (8399109761457137874330270716707554676693814732893817964443559484432826217248) (41973701386209982812929415051278494399017739178417878061362206948671886970515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41973701386209982812929415051278494399017739178417878061362206948671886970515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41973701386209982812929415051278494399017739178417878061362206948671886970515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8399109761457137874330270716707554676693814732893817964443559484432826217248 : Int) * 41973701386209982812929415051278494399017739178417878061362206948671886970515 = (8399109761457137874330270716707554676693814732893817964443559484432826217248 : Int) * 41973701386209982812929415051278494399017739178417878061362206948671886970515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH3)) = q11EdgeS000G024082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 2 3 q11EdgeS000G024082F00LogH3 q11EdgeS000G024082F00LogH2 q11EdgeS000G024082F00LogH3_exact hBridge32
theorem q11EdgeS000G024082F00LogH1_exact : hsum (q11EdgeS000G024082F00LogY ^ 2) 1 5 = q11EdgeS000G024082F00LogH1 := by
  have hBridge1 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt2 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge6 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge8 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogH1 = N3.frac (71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273) (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F00LogH2 = N3.frac (8399109761457137874330270716707554676693814732893817964443559484432826217248) (41973701386209982812929415051278494399017739178417878061362206948671886970515) := rfl
  have hInt19 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41973701386209982812929415051278494399017739178417878061362206948671886970515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3719864343402388415641 : Int) * (8399109761457137874330270716707554676693814732893817964443559484432826217248 : Int) * (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) = (31243548917967347371263584201399739198218785027829986749499965779937041397363870533114309987175968 : Int) * 5107663036932615964484761 * 41973701386209982812929415051278494399017739178417878061362206948671886970515 := rfl
  have hBridge23 : ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH2) = N3.frac (31243548917967347371263584201399739198218785027829986749499965779937041397363870533114309987175968) (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 + (31243548917967347371263584201399739198218785027829986749499965779937041397363870533114309987175968 : Int) * 3) * (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) = (71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273 : Int) * 3 * 214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH2)) = N3.frac (71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273) (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273 : Int) * 214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 = (71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273 : Int) * 214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH2)) = q11EdgeS000G024082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 1 4 q11EdgeS000G024082F00LogH2 q11EdgeS000G024082F00LogH1 q11EdgeS000G024082F00LogH2_exact hBridge32
theorem q11EdgeS000G024082F00LogH0_exact : hsum (q11EdgeS000G024082F00LogY ^ 2) 0 6 = q11EdgeS000G024082F00LogH0 := by
  have hBridge1 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt2 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge6 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge8 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F00LogH0 = N3.frac (1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308) (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F00LogH1 = N3.frac (71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273) (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915) := rfl
  have hInt19 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3719864343402388415641 : Int) * (71493751246781978463734746590768515053857758707019612798722193247118117423122904728163453943711783273 : Int) * (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) = (265947056038984332474665171166914219972244170177248122762726017321901181681574425463958363452919671690264992304965235372993 : Int) * 5107663036932615964484761 * 214387523093592033349090449019701345943978619765975348435918079844014541145176622572891018901173821915 := rfl
  have hBridge23 : ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH1) = N3.frac (265947056038984332474665171166914219972244170177248122762726017321901181681574425463958363452919671690264992304965235372993) (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 + (265947056038984332474665171166914219972244170177248122762726017321901181681574425463958363452919671690264992304965235372993 : Int) * 1) * (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) = (1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308 : Int) * 1 * 1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH1)) = N3.frac (1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308) (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308 : Int) * 1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 = (1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308 : Int) * 1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F00LogY ^ 2) * q11EdgeS000G024082F00LogH1)) = q11EdgeS000G024082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 0 5 q11EdgeS000G024082F00LogH1 q11EdgeS000G024082F00LogH0 q11EdgeS000G024082F00LogH1_exact hBridge32
theorem q11EdgeS000G024082F00LogP0_exact : (q11EdgeS000G024082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F00LogP0 := by
  have hBridge1 : q11EdgeS000G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082F00LogP1_exact : (q11EdgeS000G024082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F00LogP1 := by
  have hBridge1 : q11EdgeS000G024082F00LogP1 = N3.frac (3719864343402388415641) (5107663036932615964484761) := rfl
  have hBridge2 : q11EdgeS000G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt4 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge8 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge10 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3719864343402388415641 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 1 * 5107663036932615964484761 := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogP0 * (q11EdgeS000G024082F00LogY ^ 2)) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3719864343402388415641 : Int) * 5107663036932615964484761 = (3719864343402388415641 : Int) * 5107663036932615964484761 := rfl
  have hBridge19 : (q11EdgeS000G024082F00LogP0 * (q11EdgeS000G024082F00LogY ^ 2)) = q11EdgeS000G024082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 0 q11EdgeS000G024082F00LogP0 q11EdgeS000G024082F00LogP1 q11EdgeS000G024082F00LogP0_exact hBridge19
theorem q11EdgeS000G024082F00LogP2_exact : (q11EdgeS000G024082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F00LogP2 := by
  have hBridge1 : q11EdgeS000G024082F00LogP2 = N3.frac (13837390733316482287920355214768074173440881) (26088221698847713474034377627200632990884201227121) := rfl
  have hBridge2 : q11EdgeS000G024082F00LogP1 = N3.frac (3719864343402388415641) (5107663036932615964484761) := rfl
  have hBridge3 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt4 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge8 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge10 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge9.trans hBridge8
  have hInt11 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26088221698847713474034377627200632990884201227121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3719864343402388415641 : Int) * (3719864343402388415641 : Int) * (26088221698847713474034377627200632990884201227121 : Int) = (13837390733316482287920355214768074173440881 : Int) * 5107663036932615964484761 * 5107663036932615964484761 := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogP1 * (q11EdgeS000G024082F00LogY ^ 2)) = N3.frac (13837390733316482287920355214768074173440881) (26088221698847713474034377627200632990884201227121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26088221698847713474034377627200632990884201227121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26088221698847713474034377627200632990884201227121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13837390733316482287920355214768074173440881 : Int) * 26088221698847713474034377627200632990884201227121 = (13837390733316482287920355214768074173440881 : Int) * 26088221698847713474034377627200632990884201227121 := rfl
  have hBridge19 : (q11EdgeS000G024082F00LogP1 * (q11EdgeS000G024082F00LogY ^ 2)) = q11EdgeS000G024082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 1 q11EdgeS000G024082F00LogP1 q11EdgeS000G024082F00LogP2 q11EdgeS000G024082F00LogP1_exact hBridge19
theorem q11EdgeS000G024082F00LogP3_exact : (q11EdgeS000G024082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F00LogP3 := by
  have hBridge1 : q11EdgeS000G024082F00LogP3 = N3.frac (51473216394590610330810663448577576660226388502325829746969219721) (133249845670507881945807666829455537774659489455294850988451450630704403081) := rfl
  have hBridge2 : q11EdgeS000G024082F00LogP2 = N3.frac (13837390733316482287920355214768074173440881) (26088221698847713474034377627200632990884201227121) := rfl
  have hBridge3 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt4 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge8 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge10 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge9.trans hBridge8
  have hInt11 : (26088221698847713474034377627200632990884201227121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133249845670507881945807666829455537774659489455294850988451450630704403081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13837390733316482287920355214768074173440881 : Int) * (3719864343402388415641 : Int) * (133249845670507881945807666829455537774659489455294850988451450630704403081 : Int) = (51473216394590610330810663448577576660226388502325829746969219721 : Int) * 26088221698847713474034377627200632990884201227121 * 5107663036932615964484761 := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogP2 * (q11EdgeS000G024082F00LogY ^ 2)) = N3.frac (51473216394590610330810663448577576660226388502325829746969219721) (133249845670507881945807666829455537774659489455294850988451450630704403081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133249845670507881945807666829455537774659489455294850988451450630704403081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133249845670507881945807666829455537774659489455294850988451450630704403081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51473216394590610330810663448577576660226388502325829746969219721 : Int) * 133249845670507881945807666829455537774659489455294850988451450630704403081 = (51473216394590610330810663448577576660226388502325829746969219721 : Int) * 133249845670507881945807666829455537774659489455294850988451450630704403081 := rfl
  have hBridge19 : (q11EdgeS000G024082F00LogP2 * (q11EdgeS000G024082F00LogY ^ 2)) = q11EdgeS000G024082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 2 q11EdgeS000G024082F00LogP2 q11EdgeS000G024082F00LogP3 q11EdgeS000G024082F00LogP2_exact hBridge19
theorem q11EdgeS000G024082F00LogP4_exact : (q11EdgeS000G024082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F00LogP4 := by
  have hBridge1 : q11EdgeS000G024082F00LogP4 = N3.frac (191473382306472855445155683220367251239946369244854743293469742234113960548127202056161) (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641) := rfl
  have hBridge2 : q11EdgeS000G024082F00LogP3 = N3.frac (51473216394590610330810663448577576660226388502325829746969219721) (133249845670507881945807666829455537774659489455294850988451450630704403081) := rfl
  have hBridge3 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt4 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge8 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge10 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge9.trans hBridge8
  have hInt11 : (133249845670507881945807666829455537774659489455294850988451450630704403081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51473216394590610330810663448577576660226388502325829746969219721 : Int) * (3719864343402388415641 : Int) * (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 : Int) = (191473382306472855445155683220367251239946369244854743293469742234113960548127202056161 : Int) * 133249845670507881945807666829455537774659489455294850988451450630704403081 * 5107663036932615964484761 := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogP3 * (q11EdgeS000G024082F00LogY ^ 2)) = N3.frac (191473382306472855445155683220367251239946369244854743293469742234113960548127202056161) (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191473382306472855445155683220367251239946369244854743293469742234113960548127202056161 : Int) * 680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 = (191473382306472855445155683220367251239946369244854743293469742234113960548127202056161 : Int) * 680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 := rfl
  have hBridge19 : (q11EdgeS000G024082F00LogP3 * (q11EdgeS000G024082F00LogY ^ 2)) = q11EdgeS000G024082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 3 q11EdgeS000G024082F00LogP3 q11EdgeS000G024082F00LogP4 q11EdgeS000G024082F00LogP3_exact hBridge19
theorem q11EdgeS000G024082F00LogP5_exact : (q11EdgeS000G024082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F00LogP5 := by
  have hBridge1 : q11EdgeS000G024082F00LogP5 = N3.frac (712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201) (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801) := rfl
  have hBridge2 : q11EdgeS000G024082F00LogP4 = N3.frac (191473382306472855445155683220367251239946369244854743293469742234113960548127202056161) (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641) := rfl
  have hBridge3 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt4 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge8 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge10 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge9.trans hBridge8
  have hInt11 : (680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191473382306472855445155683220367251239946369244854743293469742234113960548127202056161 : Int) * (3719864343402388415641 : Int) * (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 : Int) = (712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201 : Int) * 680595311408228677298699838157782050615805142114207455352120888393696956016433722453622282225948641 * 5107663036932615964484761 := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogP4 * (q11EdgeS000G024082F00LogY ^ 2)) = N3.frac (712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201) (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201 : Int) * 3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 = (712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201 : Int) * 3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 := rfl
  have hBridge19 : (q11EdgeS000G024082F00LogP4 * (q11EdgeS000G024082F00LogY ^ 2)) = q11EdgeS000G024082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 4 q11EdgeS000G024082F00LogP4 q11EdgeS000G024082F00LogP5 q11EdgeS000G024082F00LogP4_exact hBridge19
theorem q11EdgeS000G024082F00LogP6_exact : (q11EdgeS000G024082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F00LogP6 := by
  have hBridge1 : q11EdgeS000G024082F00LogP6 = N3.frac (2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841) (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561) := rfl
  have hBridge2 : q11EdgeS000G024082F00LogP5 = N3.frac (712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201) (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801) := rfl
  have hBridge3 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hInt4 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge8 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge10 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge9.trans hBridge8
  have hInt11 : (3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (712255007552502144011553112696796964392029503074851208042043948631124739920644894643470072132335902292814201 : Int) * (3719864343402388415641 : Int) * (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 : Int) = (2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841 : Int) * 3476251515189452774046532943382621923020787885237624801025215126417597859668629904857998621235113491430507624794838013159801 * 5107663036932615964484761 := rfl
  have hBridge15 : (q11EdgeS000G024082F00LogP5 * (q11EdgeS000G024082F00LogY ^ 2)) = N3.frac (2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841) (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841 : Int) * 17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 = (2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841 : Int) * 17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 := rfl
  have hBridge19 : (q11EdgeS000G024082F00LogP5 * (q11EdgeS000G024082F00LogY ^ 2)) = q11EdgeS000G024082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00LogY ^ 2) 5 q11EdgeS000G024082F00LogP5 q11EdgeS000G024082F00LogP6 q11EdgeS000G024082F00LogP5_exact hBridge19
def q11EdgeS000G024082F00LogPositive : QI := ⟨((146608081907 : Rat) / 68719476736), ((1172864655257 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082F00LogPositive_exact : logPos q11EdgeS000G024082F00LogArgument q11EdgeS000G024082F00LogK = q11EdgeS000G024082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082F00LogArgument q11EdgeS000G024082F00LogK q11EdgeS000G024082F00LogDown q11EdgeS000G024082F00LogUp q11EdgeS000G024082F00LogY q11EdgeS000G024082F00LogH0 q11EdgeS000G024082F00LogP6 q11EdgeS000G024082F00LogPositive
    q11EdgeS000G024082F00LogDown_exact q11EdgeS000G024082F00LogUp_exact q11EdgeS000G024082F00LogY_exact q11EdgeS000G024082F00LogH0_exact q11EdgeS000G024082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F00LogDown = N3.frac (1160502318405) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082F00LogUp = N3.frac (580251159203) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G024082F00LogY = N3.frac (60990690629) (2260013946181) := rfl
  have hBridge7 : q11EdgeS000G024082F00LogH0 = N3.frac (1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308) (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315) := rfl
  have hBridge8 : q11EdgeS000G024082F00LogP6 = N3.frac (2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841) (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160502318405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160502318404 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260013946181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260013946180 rfl
  have hInt15 : (0 : Int) * 2260013946181 ≤ (60990690629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60990690629 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G024082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60990690629 : Int) * (1095285174340716608157132542336692819971520428020029060445705490838865226977299994455733524052513669472300166802678939380710308 : Int) * (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 : Int) = (66802199218744975686273888709405476537888595016123255441233564443399822747998368767573058600750791564578621158487287280182747245499303732 : Int) * 2260013946181 * 1095019227284677623824657877165525905751548183849851812322942764821543325795618420030269565689060749800609901810373974145337315 := rfl
  have hBridge21 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0) = N3.frac (66802199218744975686273888709405476537888595016123255441233564443399822747998368767573058600750791564578621158487287280182747245499303732) (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (66802199218744975686273888709405476537888595016123255441233564443399822747998368767573058600750791564578621158487287280182747245499303732 : Int) * (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 : Int) = (133604398437489951372547777418810953075777190032246510882467128886799645495996737535146117201501583129157242316974574560365494490998607464 : Int) * 1 * 2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) = N3.frac (133604398437489951372547777418810953075777190032246510882467128886799645495996737535146117201501583129157242316974574560365494490998607464) (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40127725920658812296349576166499368823626643837281501124806469630977913028842562552417194037194617619897966363930103511691907844456249986127680970234406590659541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60990690629 : Int) * (2649492006004351589961047230825540071170337273209314913376892044787697522220925467985742502335275590129502121631962628599575317841 : Int) * (40127725920658812296349576166499368823626643837281501124806469630977913028842562552417194037194617619897966363930103511691907844456249986127680970234406590659541 : Int) = (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989 : Int) * 2260013946181 * 17755521371214168130695159761126334619026628462777495344289235184065347117343290378163913541950749214007231066969174662150729591385878965760522292561 := rfl
  have hBridge31 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) = N3.frac (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989) (40127725920658812296349576166499368823626643837281501124806469630977913028842562552417194037194617619897966363930103511691907844456249986127680970234406590659541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260013946181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60990690629 : Int) * (60990690629 : Int) * (5107663036932615964484761 : Int) = (3719864343402388415641 : Int) * 2260013946181 * 2260013946181 := rfl
  have hBridge36 : (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) = N3.frac (3719864343402388415641) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G024082F00LogY ^ 2) = (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogY) := pow_two q11EdgeS000G024082F00LogY
  have hBridge38 : (q11EdgeS000G024082F00LogY ^ 2) = N3.frac (3719864343402388415641) (5107663036932615964484761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5107663036932615964484761 - (3719864343402388415641 : Int) * 1) * (5107663036932615964484761 : Int) = (5103943172589213576069120 : Int) * 1 * 5107663036932615964484761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2)) = N3.frac (5103943172589213576069120) (5107663036932615964484761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40127725920658812296349576166499368823626643837281501124806469630977913028842562552417194037194617619897966363930103511691907844456249986127680970234406590659541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5107663036932615964484761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40098501264342461846728959868693845051995443981079401623221262591486962006393062722764095988677001146395736984390268470354106051804667206833486393233598285086720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5103943172589213576069120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989 : Int) * 5107663036932615964484761 * (40098501264342461846728959868693845051995443981079401623221262591486962006393062722764095988677001146395736984390268470354106051804667206833486393233598285086720 : Int) = (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989 : Int) * 40127725920658812296349576166499368823626643837281501124806469630977913028842562552417194037194617619897966363930103511691907844456249986127680970234406590659541 * (5103943172589213576069120 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))) = N3.frac (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989) (40098501264342461846728959868693845051995443981079401623221262591486962006393062722764095988677001146395736984390268470354106051804667206833486393233598285086720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40098501264342461846728959868693845051995443981079401623221262591486962006393062722764095988677001146395736984390268470354106051804667206833486393233598285086720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989 : Int) * (20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 : Int) = (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989 : Int) * 1 * 40098501264342461846728959868693845051995443981079401623221262591486962006393062722764095988677001146395736984390268470354106051804667206833486393233598285086720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2)))) = N3.frac (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989) (20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G024082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G024082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G024082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G024082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((580251159203 : Int) * 1099511627776 - (1160502318405 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G024082F00LogUp - q11EdgeS000G024082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160502318405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160502318405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160502318405 : Int) = (1 : Int) * 1099511627776 * (1160502318405 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G024082F00LogUp - q11EdgeS000G024082F00LogDown) / q11EdgeS000G024082F00LogDown) = N3.frac (1) (1160502318405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15593861602799846273727928837825384186887117103753100631252713230022707446930635503297148440041056001376119938373993294026596797924037247101911375146399333089280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((133604398437489951372547777418810953075777190032246510882467128886799645495996737535146117201501583129157242316974574560365494490998607464 : Int) * 20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 - (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989 : Int) * 2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015) * (15593861602799846273727928837825384186887117103753100631252713230022707446930635503297148440041056001376119938373993294026596797924037247101911375146399333089280 : Int) = (841863280534463989390913358960002007919035420073085677999984751023383079415290858794478178681878934303040516341081188056290361151032962828739633199296230405381 : Int) * 2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 * 20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) = N3.frac (841863280534463989390913358960002007919035420073085677999984751023383079415290858794478178681878934303040516341081188056290361151032962828739633199296230405381) (15593861602799846273727928837825384186887117103753100631252713230022707446930635503297148440041056001376119938373993294026596797924037247101911375146399333089280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G024082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15593861602799846273727928837825384186887117103753100631252713230022707446930635503297148440041056001376119938373993294026596797924037247101911375146399333089280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1487146530418381335614006885321176928223334989905653060078879664423247093861640501336779445652108764779674524152182893183383636276630139074507844462051328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((841863280534463989390913358960002007919035420073085677999984751023383079415290858794478178681878934303040516341081188056290361151032962828739633199296230405381 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 15593861602799846273727928837825384186887117103753100631252713230022707446930635503297148440041056001376119938373993294026596797924037247101911375146399333089280) * (1487146530418381335614006885321176928223334989905653060078879664423247093861640501336779445652108764779674524152182893183383636276630139074507844462051328000000000000000000000 : Int) = (3172720612774140702929676596478070061312037077168654466301300750165938537363786990058165552133555603970388927921307722988111071420104902694981397518938116028300664464145470453 : Int) * 15593861602799846273727928837825384186887117103753100631252713230022707446930635503297148440041056001376119938373993294026596797924037247101911375146399333089280 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) + ((q11EdgeS000G024082F00LogK : Rat) * L2.lo)) = N3.frac (3172720612774140702929676596478070061312037077168654466301300750165938537363786990058165552133555603970388927921307722988111071420104902694981397518938116028300664464145470453) (1487146530418381335614006885321176928223334989905653060078879664423247093861640501336779445652108764779674524152182893183383636276630139074507844462051328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28068950885039723292710271908085691536396810786755581136254883814040873404475143905934867192073900802477015889073187929247874236263267044783440475263518799560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((133604398437489951372547777418810953075777190032246510882467128886799645495996737535146117201501583129157242316974574560365494490998607464 : Int) * 20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 + (161594347262220018251058493816137666752592682591896775842805956381177671563006318207985464742787103551043869946254161279006325731224775211989 : Int) * 2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015) * (28068950885039723292710271908085691536396810786755581136254883814040873404475143905934867192073900802477015889073187929247874236263267044783440475263518799560704 : Int) = (1515353904962035181356108218462219665357227538816739687307232063099400515307380223697358202003799772727832230693750028444245485921370984672949051806162585323255 : Int) * 2474758724999713622096395310985106573189740695532667287160048482286938757974018516931901894622119185580315093111046221271583452094501044015 * 20049250632171230923364479934346922525997721990539700811610631295743481003196531361382047994338500573197868492195134235177053025902333603416743196616799142543360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) = N3.frac (1515353904962035181356108218462219665357227538816739687307232063099400515307380223697358202003799772727832230693750028444245485921370984672949051806162585323255) (28068950885039723292710271908085691536396810786755581136254883814040873404475143905934867192073900802477015889073187929247874236263267044783440475263518799560704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28068950885039723292710271908085691536396810786755581136254883814040873404475143905934867192073900802477015889073187929247874236263267044783440475263518799560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160502318405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46781584808399538821183786513476152560661351311259301893758139690068122340791906509891445320123168004128359815121979882079790393772111741305734125439197999267840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1515353904962035181356108218462219665357227538816739687307232063099400515307380223697358202003799772727832230693750028444245485921370984672949051806162585323255 : Int) * 1160502318405 + (1 : Int) * 28068950885039723292710271908085691536396810786755581136254883814040873404475143905934867192073900802477015889073187929247874236263267044783440475263518799560704) * (46781584808399538821183786513476152560661351311259301893758139690068122340791906509891445320123168004128359815121979882079790393772111741305734125439197999267840 : Int) = (2525589841643703465135399526618737198261500835248354131773512303984754502267772822264249400368818300761194527988132887039809253345643383313958792410025998835953 : Int) * 28068950885039723292710271908085691536396810786755581136254883814040873404475143905934867192073900802477015889073187929247874236263267044783440475263518799560704 * 1160502318405 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) + ((q11EdgeS000G024082F00LogUp - q11EdgeS000G024082F00LogDown) / q11EdgeS000G024082F00LogDown)) = N3.frac (2525589841643703465135399526618737198261500835248354131773512303984754502267772822264249400368818300761194527988132887039809253345643383313958792410025998835953) (46781584808399538821183786513476152560661351311259301893758139690068122340791906509891445320123168004128359815121979882079790393772111741305734125439197999267840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G024082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46781584808399538821183786513476152560661351311259301893758139690068122340791906509891445320123168004128359815121979882079790393772111741305734125439197999267840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4461439591255144006842020655963530784670004969716959180236638993269741281584921504010338336956326294339023572456548679550150908829890417223523533386153984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2525589841643703465135399526618737198261500835248354131773512303984754502267772822264249400368818300761194527988132887039809253345643383313958792410025998835953 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 46781584808399538821183786513476152560661351311259301893758139690068122340791906509891445320123168004128359815121979882079790393772111741305734125439197999267840) * (4461439591255144006842020655963530784670004969716959180236638993269741281584921504010338336956326294339023572456548679550150908829890417223523533386153984000000000000000000000 : Int) = (9518161838326266512733331795599135739257608760971593506350147644713245220408085238606257371059933972077120163864674933918263425264372633735920303396033788816306031094645654561 : Int) * 46781584808399538821183786513476152560661351311259301893758139690068122340791906509891445320123168004128359815121979882079790393772111741305734125439197999267840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) + ((q11EdgeS000G024082F00LogUp - q11EdgeS000G024082F00LogDown) / q11EdgeS000G024082F00LogDown)) + ((q11EdgeS000G024082F00LogK : Rat) * L2.hi)) = N3.frac (9518161838326266512733331795599135739257608760971593506350147644713245220408085238606257371059933972077120163864674933918263425264372633735920303396033788816306031094645654561) (4461439591255144006842020655963530784670004969716959180236638993269741281584921504010338336956326294339023572456548679550150908829890417223523533386153984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1487146530418381335614006885321176928223334989905653060078879664423247093861640501336779445652108764779674524152182893183383636276630139074507844462051328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345729310512 : Int) * 1487146530418381335614006885321176928223334989905653060078879664423247093861640501336779445652108764779674524152182893183383636276630139074507844462051328000000000000000000000 ≤ (3172720612774140702929676596478070061312037077168654466301300750165938537363786990058165552133555603970388927921307722988111071420104902694981397518938116028300664464145470453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140938036931525376789312286484309959580564976722418320119641699352308588647471790720842846631227511292921150478256934243926464753129826383976562693659732114985006635342102528 rfl
  have hInt114 : (3172720612774140702929676596478070061312037077168654466301300750165938537363786990058165552133555603970388927921307722988111071420104902694981397518938116028300664464145470453 : Int) * 1099511627776 < ((2345729310512 : Int)+1) * 1487146530418381335614006885321176928223334989905653060078879664423247093861640501336779445652108764779674524152182893183383636276630139074507844462051328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346208493486855958824694598836866968642770013183234739959237965070938505214168710615936599020881253486753373673925958939457171523500312690531281768391595885014993364657897471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) + ((q11EdgeS000G024082F00LogK : Rat) * L2.lo))) = N3.frac (2345729310512) 1099511627776 := root129_rdn_cert (2345729310512 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4461439591255144006842020655963530784670004969716959180236638993269741281584921504010338336956326294339023572456548679550150908829890417223523533386153984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345729310514 : Int)-1) * 4461439591255144006842020655963530784670004969716959180236638993269741281584921504010338336956326294339023572456548679550150908829890417223523533386153984000000000000000000000 < (9518161838326266512733331795599135739257608760971593506350147644713245220408085238606257371059933972077120163864674933918263425264372633735920303396033788816306031094645654561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3188341358167405762065600652889886722789172844185347593472109160254792231925488020892090680265663489046559844778978072956505659328227134048370854545234708239914764290108686335 rfl
  have hInt118 : (9518161838326266512733331795599135739257608760971593506350147644713245220408085238606257371059933972077120163864674933918263425264372633735920303396033788816306031094645654561 : Int) * 1099511627776 ≤ (2345729310514 : Int) * 4461439591255144006842020655963530784670004969716959180236638993269741281584921504010338336956326294339023572456548679550150908829890417223523533386153984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1273098233087738244776420003073644061880832125531611586764529833014949049659433483118247656690662805292463727677570606593645249501663283175152678840919275760085235709891313664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) + ((q11EdgeS000G024082F00LogUp - q11EdgeS000G024082F00LogDown) / q11EdgeS000G024082F00LogDown)) + ((q11EdgeS000G024082F00LogK : Rat) * L2.hi))) = N3.frac (2345729310514) 1099511627776 := root129_rup_cert (2345729310514 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G024082F00LogPositive.lo = N3.frac (146608081907) (68719476736) := rfl
  have hBridge121 : q11EdgeS000G024082F00LogPositive.hi = N3.frac (1172864655257) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345729310512 : Int) * 68719476736 = (146608081907 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) + ((q11EdgeS000G024082F00LogK : Rat) * L2.lo))) = q11EdgeS000G024082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345729310514 : Int) * 549755813888 = (1172864655257 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G024082F00LogY * q11EdgeS000G024082F00LogP6) / ((1 : Rat) - (q11EdgeS000G024082F00LogY ^ 2))))) + ((q11EdgeS000G024082F00LogUp - q11EdgeS000G024082F00LogDown) / q11EdgeS000G024082F00LogDown)) + ((q11EdgeS000G024082F00LogK : Rat) * L2.hi))) = q11EdgeS000G024082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G024082F00LogValue : QI := ⟨((146608081907 : Rat) / 68719476736), ((1172864655257 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082F00LogValue_exact : logI q11EdgeS000G024082F00LogArgument = q11EdgeS000G024082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082F00LogArgument q11EdgeS000G024082F00LogK q11EdgeS000G024082F00LogPositive q11EdgeS000G024082F00LogValue q11EdgeS000G024082F00LogK_exact q11EdgeS000G024082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F00LogArgument = N3.frac (211243283027482608003321042234094470971340841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (211243283027482608003321042234094470971340841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211243283027482608003321042234094470971340840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F00LogPositive.lo = N3.frac (146608081907) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G024082F00LogPositive.hi = N3.frac (1172864655257) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G024082F00LogValue.lo = N3.frac (146608081907) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G024082F00LogValue.hi = N3.frac (1172864655257) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146608081907 : Int) * 68719476736 = (146608081907 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G024082F00LogPositive.lo = q11EdgeS000G024082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172864655257 : Int) * 549755813888 = (1172864655257 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G024082F00LogPositive.hi = q11EdgeS000G024082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082F00AtanMagnitude : Rat := ((14532617737666283926221 : Rat) / 215185311650000000000)
def q11EdgeS000G024082F00AtanReduced : Rat := ((215185311650000000000 : Rat) / 14532617737666283926221)
def q11EdgeS000G024082F00AtanRatio : Rat := ((215185311650000000000 : Rat) / 14532617737666283926221)
def q11EdgeS000G024082F00AtanDown : Rat := ((8140266143 : Rat) / 549755813888)
def q11EdgeS000G024082F00AtanUp : Rat := ((16280532287 : Rat) / 1099511627776)
def q11EdgeS000G024082F00AtanIndex : Nat := 0
theorem q11EdgeS000G024082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082F00AtanArgument = q11EdgeS000G024082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082F00AtanArgument = N3.frac (14532617737666283926221) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (14532617737666283926221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532617737666283926221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082F00AtanMagnitude = N3.frac (14532617737666283926221) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532617737666283926221 : Int) * 215185311650000000000 = (14532617737666283926221 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082F00AtanArgument = q11EdgeS000G024082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082F00AtanMagnitude = q11EdgeS000G024082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G024082F00AtanMagnitude = N3.frac (14532617737666283926221) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (14532617737666283926221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14317432426016283926220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (14532617737666283926221 : Int) = (215185311650000000000 : Int) * 1 * (14532617737666283926221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082F00AtanMagnitude) = N3.frac (215185311650000000000) (14532617737666283926221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082F00AtanReduced = N3.frac (215185311650000000000) (14532617737666283926221) := rfl
  have hInt14 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 14532617737666283926221 = (215185311650000000000 : Int) * 14532617737666283926221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082F00AtanMagnitude) = q11EdgeS000G024082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082F00AtanIndex_exact : atIdx q11EdgeS000G024082F00AtanReduced = q11EdgeS000G024082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G024082F00AtanReduced = N3.frac (215185311650000000000) (14532617737666283926221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532617737666283926221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532617737666283926220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 14532617737666283926221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12811135244466283926220 rfl
  have hBridge13 : q11EdgeS000G024082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082F00AtanIndex]
theorem q11EdgeS000G024082F00AtanRatio_exact : (q11EdgeS000G024082F00AtanReduced - (q11EdgeS000G024082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082F00AtanReduced * ((q11EdgeS000G024082F00AtanIndex : Rat) / 4)) = q11EdgeS000G024082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G024082F00AtanReduced = N3.frac (215185311650000000000) (14532617737666283926221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 14532617737666283926221) * (14532617737666283926221 : Int) = (215185311650000000000 : Int) * 14532617737666283926221 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082F00AtanReduced - ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (14532617737666283926221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532617737666283926221 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082F00AtanReduced * ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082F00AtanReduced * ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (14532617737666283926221 : Int) = (215185311650000000000 : Int) * 14532617737666283926221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F00AtanReduced - ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F00AtanReduced * ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (14532617737666283926221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082F00AtanRatio = N3.frac (215185311650000000000) (14532617737666283926221) := rfl
  have hInt35 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532617737666283926221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 14532617737666283926221 = (215185311650000000000 : Int) * 14532617737666283926221 := rfl
  have hBridge38 : ((q11EdgeS000G024082F00AtanReduced - ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F00AtanReduced * ((q11EdgeS000G024082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082F00AtanDown_exact : rdn q11EdgeS000G024082F00AtanRatio = q11EdgeS000G024082F00AtanDown := by
  have hBridge1 : q11EdgeS000G024082F00AtanRatio = N3.frac (215185311650000000000) (14532617737666283926221) := rfl
  have hInt2 : 0 < (14532617737666283926221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16280532286 : Int) * 14532617737666283926221 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7605142635916167528794 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((16280532286 : Int)+1) * 14532617737666283926221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6927475101750116397426 rfl
  have hBridge5 : (rdn q11EdgeS000G024082F00AtanRatio) = N3.frac (16280532286) 1099511627776 := root129_rdn_cert (16280532286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16280532286 : Int) * 549755813888 = (8140266143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082F00AtanRatio) = q11EdgeS000G024082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082F00AtanUp_exact : rup q11EdgeS000G024082F00AtanRatio = q11EdgeS000G024082F00AtanUp := by
  have hBridge1 : q11EdgeS000G024082F00AtanRatio = N3.frac (215185311650000000000) (14532617737666283926221) := rfl
  have hInt2 : 0 < (14532617737666283926221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16280532287 : Int)-1) * 14532617737666283926221 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7605142635916167528793 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (16280532287 : Int) * 14532617737666283926221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6927475101750116397427 rfl
  have hBridge5 : (rup q11EdgeS000G024082F00AtanRatio) = N3.frac (16280532287) 1099511627776 := root129_rup_cert (16280532287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F00AtanUp = N3.frac (16280532287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16280532287 : Int) * 1099511627776 = (16280532287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082F00AtanRatio) = q11EdgeS000G024082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082F00AtanH0 : Rat := ((8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G024082F00AtanH1 : Rat := ((9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G024082F00AtanH2 : Rat := ((19128645246698579249666015685788079213033273727880685970778708833426168837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G024082F00AtanH3 : Rat := ((9041499575159411517602336742087473375718034010815 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G024082F00AtanH4 : Rat := ((3323949628544320381573943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G024082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F00AtanP1 : Rat := ((66263932878872096449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G024082F00AtanP2 : Rat := ((4390908800575666444004116852660358409601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G024082F00AtanP3 : Rat := ((290958886038594744978470632541979053033809649533758319606849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G024082F00AtanP4 : Rat := ((19280080094972837710016159703901687307605008656916833357802638621234762088979201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G024082F00AtanP5 : Rat := ((1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G024082F00AtanP6 : Rat := ((84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G024082F00AtanH6_exact : hsum (-q11EdgeS000G024082F00AtanDown ^ 2) 6 0 = q11EdgeS000G024082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge8 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (-66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082F00AtanH5_exact : hsum (-q11EdgeS000G024082F00AtanDown ^ 2) 5 1 = q11EdgeS000G024082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge8 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (-66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-66263932878872096449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH6)) = q11EdgeS000G024082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F00AtanDown ^ 2) 5 0 q11EdgeS000G024082F00AtanH6 q11EdgeS000G024082F00AtanH5 q11EdgeS000G024082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fdc22fc7fccbedd : q11EdgeS000G024082F00AtanH4 = N3.frac (3323949628544320381573943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanH4_exact : hsum (-q11EdgeS000G024082F00AtanDown ^ 2) 4 2 = q11EdgeS000G024082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge8 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (-66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F00AtanH4 = N3.frac (3323949628544320381573943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fdc22fc7fccbedd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66263932878872096449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-66263932878872096449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH5) = N3.frac (-66263932878872096449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-66263932878872096449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323949628544320381573943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH5)) = N3.frac (3323949628544320381573943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323949628544320381573943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323949628544320381573943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH5)) = q11EdgeS000G024082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F00AtanDown ^ 2) 4 1 q11EdgeS000G024082F00AtanH5 q11EdgeS000G024082F00AtanH4 q11EdgeS000G024082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58e582bb9aa7c7d0 : q11EdgeS000G024082F00AtanH3 = N3.frac (9041499575159411517602336742087473375718034010815) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanH3_exact : hsum (-q11EdgeS000G024082F00AtanDown ^ 2) 3 3 = q11EdgeS000G024082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge8 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (-66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F00AtanH3 = N3.frac (9041499575159411517602336742087473375718034010815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58e582bb9aa7c7d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F00AtanH4 = N3.frac (3323949628544320381573943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fdc22fc7fccbedd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-66263932878872096449 : Int) * (3323949628544320381573943 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-220257975078612683280451477789686914721228407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH4) = N3.frac (-220257975078612683280451477789686914721228407) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-220257975078612683280451477789686914721228407 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041499575159411517602336742087473375718034010815 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH4)) = N3.frac (9041499575159411517602336742087473375718034010815) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041499575159411517602336742087473375718034010815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041499575159411517602336742087473375718034010815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH4)) = q11EdgeS000G024082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F00AtanDown ^ 2) 3 2 q11EdgeS000G024082F00AtanH4 q11EdgeS000G024082F00AtanH3 q11EdgeS000G024082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c129b9680de1b4a3 : q11EdgeS000G024082F00AtanH2 = N3.frac (19128645246698579249666015685788079213033273727880685970778708833426168837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanH2_exact : hsum (-q11EdgeS000G024082F00AtanDown ^ 2) 2 4 = q11EdgeS000G024082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge8 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (-66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F00AtanH2 = N3.frac (19128645246698579249666015685788079213033273727880685970778708833426168837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c129b9680de1b4a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F00AtanH3 = N3.frac (9041499575159411517602336742087473375718034010815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58e582bb9aa7c7d0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-66263932878872096449 : Int) * (9041499575159411517602336742087473375718034010815 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-599125320972713820625512888767068232240068595125112026361662989095935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH3) = N3.frac (-599125320972713820625512888767068232240068595125112026361662989095935) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-599125320972713820625512888767068232240068595125112026361662989095935 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128645246698579249666015685788079213033273727880685970778708833426168837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH3)) = N3.frac (19128645246698579249666015685788079213033273727880685970778708833426168837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128645246698579249666015685788079213033273727880685970778708833426168837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128645246698579249666015685788079213033273727880685970778708833426168837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH3)) = q11EdgeS000G024082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F00AtanDown ^ 2) 2 3 q11EdgeS000G024082F00AtanH3 q11EdgeS000G024082F00AtanH2 q11EdgeS000G024082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69a54da8db266764 : q11EdgeS000G024082F00AtanH1 = N3.frac (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanH1_exact : hsum (-q11EdgeS000G024082F00AtanDown ^ 2) 1 5 = q11EdgeS000G024082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge8 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (-66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F00AtanH1 = N3.frac (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69a54da8db266764
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F00AtanH2 = N3.frac (19128645246698579249666015685788079213033273727880685970778708833426168837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c129b9680de1b4a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-66263932878872096449 : Int) * (19128645246698579249666015685788079213033273727880685970778708833426168837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1267539264690990430091659027257735236220537996733103644897206370060457564322099217232422159813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH2) = N3.frac (-1267539264690990430091659027257735236220537996733103644897206370060457564322099217232422159813) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1267539264690990430091659027257735236220537996733103644897206370060457564322099217232422159813 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH2)) = N3.frac (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH2)) = q11EdgeS000G024082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F00AtanDown ^ 2) 1 4 q11EdgeS000G024082F00AtanH2 q11EdgeS000G024082F00AtanH1 q11EdgeS000G024082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ba5c84a0677ddaef : q11EdgeS000G024082F00AtanH0 = N3.frac (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanH0_exact : hsum (-q11EdgeS000G024082F00AtanDown ^ 2) 0 6 = q11EdgeS000G024082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge8 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (-66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F00AtanH0 = N3.frac (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba5c84a0677ddaef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F00AtanH1 = N3.frac (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69a54da8db266764
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-66263932878872096449 : Int) * (9635705220456602545375572679354901219318950256229571385764606922671594945860052257331678556011067 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-638499723968933767885061862564010189042278101616331046381880807166282026776817262306849630043162698197067525135401083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH1) = N3.frac (-638499723968933767885061862564010189042278101616331046381880807166282026776817262306849630043162698197067525135401083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-638499723968933767885061862564010189042278101616331046381880807166282026776817262306849630043162698197067525135401083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH1)) = N3.frac (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F00AtanDown ^ 2)) * q11EdgeS000G024082F00AtanH1)) = q11EdgeS000G024082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F00AtanDown ^ 2) 0 5 q11EdgeS000G024082F00AtanH1 q11EdgeS000G024082F00AtanH0 q11EdgeS000G024082F00AtanH1_exact hBridge33
theorem q11EdgeS000G024082F00AtanP0_exact : (q11EdgeS000G024082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb97afe840386bb5 : q11EdgeS000G024082F00AtanP1 = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanP1_exact : (q11EdgeS000G024082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G024082F00AtanP1 = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb97afe840386bb5
  have hBridge2 : q11EdgeS000G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge10 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (66263932878872096449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00AtanP0 * (q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66263932878872096449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (66263932878872096449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F00AtanP0 * (q11EdgeS000G024082F00AtanDown ^ 2)) = q11EdgeS000G024082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00AtanDown ^ 2) 0 q11EdgeS000G024082F00AtanP0 q11EdgeS000G024082F00AtanP1 q11EdgeS000G024082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1e7dbe6c7ad04aa : q11EdgeS000G024082F00AtanP2 = N3.frac (4390908800575666444004116852660358409601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanP2_exact : (q11EdgeS000G024082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G024082F00AtanP2 = N3.frac (4390908800575666444004116852660358409601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1e7dbe6c7ad04aa
  have hBridge2 : q11EdgeS000G024082F00AtanP1 = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb97afe840386bb5
  have hBridge3 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge10 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66263932878872096449 : Int) * (66263932878872096449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4390908800575666444004116852660358409601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00AtanP1 * (q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (4390908800575666444004116852660358409601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4390908800575666444004116852660358409601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4390908800575666444004116852660358409601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F00AtanP1 * (q11EdgeS000G024082F00AtanDown ^ 2)) = q11EdgeS000G024082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00AtanDown ^ 2) 1 q11EdgeS000G024082F00AtanP1 q11EdgeS000G024082F00AtanP2 q11EdgeS000G024082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6182716c273d40c2 : q11EdgeS000G024082F00AtanP3 = N3.frac (290958886038594744978470632541979053033809649533758319606849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanP3_exact : (q11EdgeS000G024082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G024082F00AtanP3 = N3.frac (290958886038594744978470632541979053033809649533758319606849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6182716c273d40c2
  have hBridge2 : q11EdgeS000G024082F00AtanP2 = N3.frac (4390908800575666444004116852660358409601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1e7dbe6c7ad04aa
  have hBridge3 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge10 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4390908800575666444004116852660358409601 : Int) * (66263932878872096449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (290958886038594744978470632541979053033809649533758319606849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00AtanP2 * (q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (290958886038594744978470632541979053033809649533758319606849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290958886038594744978470632541979053033809649533758319606849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (290958886038594744978470632541979053033809649533758319606849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F00AtanP2 * (q11EdgeS000G024082F00AtanDown ^ 2)) = q11EdgeS000G024082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00AtanDown ^ 2) 2 q11EdgeS000G024082F00AtanP2 q11EdgeS000G024082F00AtanP3 q11EdgeS000G024082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a6bff319d036223 : q11EdgeS000G024082F00AtanP4 = N3.frac (19280080094972837710016159703901687307605008656916833357802638621234762088979201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanP4_exact : (q11EdgeS000G024082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G024082F00AtanP4 = N3.frac (19280080094972837710016159703901687307605008656916833357802638621234762088979201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a6bff319d036223
  have hBridge2 : q11EdgeS000G024082F00AtanP3 = N3.frac (290958886038594744978470632541979053033809649533758319606849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6182716c273d40c2
  have hBridge3 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge10 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290958886038594744978470632541979053033809649533758319606849 : Int) * (66263932878872096449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (19280080094972837710016159703901687307605008656916833357802638621234762088979201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00AtanP3 * (q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (19280080094972837710016159703901687307605008656916833357802638621234762088979201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19280080094972837710016159703901687307605008656916833357802638621234762088979201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (19280080094972837710016159703901687307605008656916833357802638621234762088979201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F00AtanP3 * (q11EdgeS000G024082F00AtanDown ^ 2)) = q11EdgeS000G024082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00AtanDown ^ 2) 3 q11EdgeS000G024082F00AtanP3 q11EdgeS000G024082F00AtanP4 q11EdgeS000G024082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e45d756b1fc0758f : q11EdgeS000G024082F00AtanP5 = N3.frac (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanP5_exact : (q11EdgeS000G024082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G024082F00AtanP5 = N3.frac (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e45d756b1fc0758f
  have hBridge2 : q11EdgeS000G024082F00AtanP4 = N3.frac (19280080094972837710016159703901687307605008656916833357802638621234762088979201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a6bff319d036223
  have hBridge3 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge10 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19280080094972837710016159703901687307605008656916833357802638621234762088979201 : Int) * (66263932878872096449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00AtanP4 * (q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F00AtanP4 * (q11EdgeS000G024082F00AtanDown ^ 2)) = q11EdgeS000G024082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00AtanDown ^ 2) 4 q11EdgeS000G024082F00AtanP4 q11EdgeS000G024082F00AtanP5 q11EdgeS000G024082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_63607f5f6bb7ffc1 : q11EdgeS000G024082F00AtanP6 = N3.frac (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanP6_exact : (q11EdgeS000G024082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G024082F00AtanP6 = N3.frac (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_63607f5f6bb7ffc1
  have hBridge2 : q11EdgeS000G024082F00AtanP5 = N3.frac (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e45d756b1fc0758f
  have hBridge3 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8140266143 : Int) * (8140266143 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (66263932878872096449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F00AtanDown ^ 2) = (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanDown) := pow_two q11EdgeS000G024082F00AtanDown
  have hBridge10 : (q11EdgeS000G024082F00AtanDown ^ 2) = N3.frac (66263932878872096449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1277573933312558072636959429433028147072472385524616674794056832828455168128825930615229061226957249 : Int) * (66263932878872096449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F00AtanP5 * (q11EdgeS000G024082F00AtanDown ^ 2)) = N3.frac (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F00AtanP5 * (q11EdgeS000G024082F00AtanDown ^ 2)) = q11EdgeS000G024082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F00AtanDown ^ 2) 5 q11EdgeS000G024082F00AtanP5 q11EdgeS000G024082F00AtanP6 q11EdgeS000G024082F00AtanP5_exact hBridge19
def q11EdgeS000G024082F00AtanSeries : QI := ⟨((279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Rat) / (45045 * 2 ^ 507)), ((279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G024082F00AtanShifted : QI := ⟨((279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Rat) / (45045 * 2 ^ 507)), ((279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G024082F00AtanPositive : QI := ⟨((560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221 : Rat) / (859165191650390625 * 2 ^ 507)), ((560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G024082F00AtanValue : QI := ⟨((1710829483565 : Rat) / 1099511627776), ((1710829483567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_329b8ef3ac51e941 : q11EdgeS000G024082F00AtanSeries.lo = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7879b574d66b03bb : q11EdgeS000G024082F00AtanSeries.hi = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanSeries_exact : atser q11EdgeS000G024082F00AtanRatio = q11EdgeS000G024082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082F00AtanRatio q11EdgeS000G024082F00AtanDown q11EdgeS000G024082F00AtanUp q11EdgeS000G024082F00AtanH0 q11EdgeS000G024082F00AtanP6 q11EdgeS000G024082F00AtanSeries
    q11EdgeS000G024082F00AtanDown_exact q11EdgeS000G024082F00AtanUp_exact q11EdgeS000G024082F00AtanH0_exact q11EdgeS000G024082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F00AtanDown = N3.frac (8140266143) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G024082F00AtanUp = N3.frac (16280532287) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082F00AtanH0 = N3.frac (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba5c84a0677ddaef
  have hBridge7 : q11EdgeS000G024082F00AtanP6 = N3.frac (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_63607f5f6bb7ffc1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (8140266143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8140266143 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8140266143 : Int) * (8737150394388470776347114870745283787225440702516801122037831664518364978020444607924920835053235729807080755605304115077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (71122729541739565850243344398059654790078070858951651062388972263812180832296764403698142559539142413946475396520714559179878938011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanH0) = N3.frac (71122729541739565850243344398059654790078070858951651062388972263812180832296764403698142559539142413946475396520714559179878938011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8140266143 : Int) * (84657073364819964010269372796212331118460632286290691068299513648036104919534608701514270826366709121529165621927708801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (689131108077111040323274279682852477642710407278464795559351031532474723318083314529689811639205553964313139299217666346343424543 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanP6) = N3.frac (689131108077111040323274279682852477642710407278464795559351031532474723318083314529689811639205553964313139299217666346343424543) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (689131108077111040323274279682852477642710407278464795559351031532474723318083314529689811639205553964313139299217666346343424543 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (689131108077111040323274279682852477642710407278464795559351031532474723318083314529689811639205553964313139299217666346343424543 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanP6) / (13 : Rat)) = N3.frac (689131108077111040323274279682852477642710407278464795559351031532474723318083314529689811639205553964313139299217666346343424543) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((71122729541739565850243344398059654790078070858951651062388972263812180832296764403698142559539142413946475396520714559179878938011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (689131108077111040323274279682852477642710407278464795559351031532474723318083314529689811639205553964313139299217666346343424543 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanH0) - ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanP6) / (13 : Rat))) = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((71122729541739565850243344398059654790078070858951651062388972263812180832296764403698142559539142413946475396520714559179878938011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (689131108077111040323274279682852477642710407278464795559351031532474723318083314529689811639205553964313139299217666346343424543 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (279441838339550587646726799635584061158874760628431874693252219848238892695823636152899262977440716046344572134330887774819428751047741118050742125955323287 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanH0) + ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanP6) / (13 : Rat))) = N3.frac (279441838339550587646726799635584061158874760628431874693252219848238892695823636152899262977440716046344572134330887774819428751047741118050742125955323287) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16280532287 : Int) * 549755813888 - (8140266143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G024082F00AtanUp - q11EdgeS000G024082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((279441838339550587646726799635584061158874760628431874693252219848238892695823636152899262977440716046344572134330887774819428751047741118050742125955323287 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanH0) + ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F00AtanUp - q11EdgeS000G024082F00AtanDown)) = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082F00AtanSeries.lo = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_329b8ef3ac51e941
  have hBridge52 : q11EdgeS000G024082F00AtanSeries.hi = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7879b574d66b03bb
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanH0) - ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanP6) / (13 : Rat))) = q11EdgeS000G024082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanH0) + ((q11EdgeS000G024082F00AtanDown * q11EdgeS000G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F00AtanUp - q11EdgeS000G024082F00AtanDown)) = q11EdgeS000G024082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_65fdb2255e9ade31 : q11EdgeS000G024082F00AtanShifted.lo = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93733595087fee59 : q11EdgeS000G024082F00AtanShifted.hi = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanShifted_exact : atanS q11EdgeS000G024082F00AtanReduced = q11EdgeS000G024082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082F00AtanReduced q11EdgeS000G024082F00AtanRatio q11EdgeS000G024082F00AtanIndex q11EdgeS000G024082F00AtanSeries q11EdgeS000G024082F00AtanShifted
    q11EdgeS000G024082F00AtanIndex_exact q11EdgeS000G024082F00AtanRatio_exact q11EdgeS000G024082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F00AtanSeries.lo = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_329b8ef3ac51e941
  have hBridge5 : q11EdgeS000G024082F00AtanSeries.hi = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7879b574d66b03bb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082F00AtanSeries.lo) = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082F00AtanSeries.hi) = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082F00AtanShifted.lo = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65fdb2255e9ade31
  have hBridge17 : q11EdgeS000G024082F00AtanShifted.hi = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93733595087fee59
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082F00AtanSeries.lo) = q11EdgeS000G024082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082F00AtanSeries.hi) = q11EdgeS000G024082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_35cf84a3478e621e : q11EdgeS000G024082F00AtanPositive.lo = N3.frac (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b735699458cbfdd : q11EdgeS000G024082F00AtanPositive.hi = N3.frac (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F00AtanPositive_exact : atanP q11EdgeS000G024082F00AtanMagnitude = q11EdgeS000G024082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082F00AtanMagnitude q11EdgeS000G024082F00AtanReduced q11EdgeS000G024082F00AtanShifted q11EdgeS000G024082F00AtanPositive
    q11EdgeS000G024082F00AtanReduced_exact q11EdgeS000G024082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F00AtanMagnitude = N3.frac (14532617737666283926221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (14532617737666283926221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14317432426016283926220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082F00AtanShifted.lo = N3.frac (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65fdb2255e9ade31
  have hBridge24 : q11EdgeS000G024082F00AtanShifted.hi = N3.frac (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93733595087fee59
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (279441838356716012872432838461583090360050685462714785256770728819241178492494152507286023519227726350604215181315067964316958210071844397405422400811505047 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F00AtanShifted.hi) = N3.frac (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (279441838339550587646722023957005086779365320337673672525582155865116452934790409850250742927608121728974881383936228080330456060992397539622961966023240297 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F00AtanShifted.lo) = N3.frac (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082F00AtanPositive.lo = N3.frac (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35cf84a3478e621e
  have hBridge46 : q11EdgeS000G024082F00AtanPositive.hi = N3.frac (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b735699458cbfdd
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F00AtanShifted.hi) = q11EdgeS000G024082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F00AtanShifted.lo) = q11EdgeS000G024082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082F00AtanValue_exact : atanI q11EdgeS000G024082F00AtanArgument = q11EdgeS000G024082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082F00AtanArgument q11EdgeS000G024082F00AtanMagnitude q11EdgeS000G024082F00AtanPositive q11EdgeS000G024082F00AtanValue
    q11EdgeS000G024082F00AtanMagnitude_exact q11EdgeS000G024082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F00AtanArgument = N3.frac (14532617737666283926221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (14532617737666283926221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532617737666283926221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F00AtanPositive.lo = N3.frac (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35cf84a3478e621e
  have hBridge10 : q11EdgeS000G024082F00AtanPositive.hi = N3.frac (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b735699458cbfdd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710829483565 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92989613559439305305540988756468273107642648592236766704009222847954217398470411021597012061671344527895044401575918783318597320965318209549873848740945742201263275114496 rfl
  have hInt13 : (560133277398542786741122570137140787782852617576029800583640873896059203698423842674860564985973893805548517648619401795974282027785973314737079729687035054333890862601221 : Int) * 1099511627776 < ((1710829483565 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 266995444869959402054674172116576658073018095948802914551544633782637449737878625415700110274315844824794630126075310217194565084086946268202039054734254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G024082F00AtanPositive.lo) = N3.frac (1710829483565) 1099511627776 := root129_rdn_cert (1710829483565 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710829483567 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92989615538578246388106735048540307919660788335743830735054360608768825190671775472405728394584635180621068823040098350695269884640902065631062726625087210190240871350271 rfl
  have hInt17 : (560133277398870191246281542641975807816172502987424770584301039743286129200452492059351629106865668677936368422145095034226120410286737219935996792070654087560968298212347 : Int) * 1099511627776 ≤ (1710829483567 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266995442890820460972108425824504623260999956205295850520499496021822841945677260964891393941402554172068605704611130649817892520411362412120850176850112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G024082F00AtanPositive.hi) = N3.frac (1710829483567) 1099511627776 := root129_rup_cert (1710829483567 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082F00AtanValue.lo = N3.frac (1710829483565) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082F00AtanValue.hi = N3.frac (1710829483567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710829483565 : Int) * 1099511627776 = (1710829483565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082F00AtanPositive.lo) = q11EdgeS000G024082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710829483567 : Int) * 1099511627776 = (1710829483567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082F00AtanPositive.hi) = q11EdgeS000G024082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082F00 : EV := ⟨⟨((286730105197 : Rat) / 1099511627776), ((286730105201 : Rat) / 1099511627776)⟩, ⟨((146608081907 : Rat) / 137438953472), ((1172864655257 : Rat) / 1099511627776)⟩, ⟨((1710829483565 : Rat) / 1099511627776), ((1710829483567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082F00AtU_exact : edge q11EdgeS000G024082F00U q11EdgeS000G024082Y = q11EdgeS000G024082F00 := by
  refine q11Edge082_exact q11EdgeS000G024082F00U q11EdgeS000G024082Y q11EdgeS000G024082F00LogArgument q11EdgeS000G024082F00AtanArgument q11EdgeS000G024082F00LogValue q11EdgeS000G024082F00AtanValue q11EdgeS000G024082F00
    q11EdgeS000G024082F00LogArgument_exact q11EdgeS000G024082F00AtanArgument_exact q11EdgeS000G024082F00LogValue_exact q11EdgeS000G024082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F00U = N3.frac (14532617737666283926221) (5001765973888747645000) := rfl
  have hBridge5 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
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
  have hInt17 : 0 < (5001765973888747645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001765973888747644999 rfl
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (14532617737666283926221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532617737666283926221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082F00LogValue.lo = N3.frac (146608081907) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G024082F00LogValue.hi = N3.frac (1172864655257) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (146608081907 : Int) * (137438953472 : Int) = (146608081907 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.lo) = N3.frac (146608081907) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172864655257 : Int) * (1099511627776 : Int) = (1172864655257 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.hi) = N3.frac (1172864655257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082F00AtanValue.lo = N3.frac (1710829483565) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082F00AtanValue.hi = N3.frac (1710829483567) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((146608081907 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9169128435 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.lo) - (1 : Rat)) = N3.frac (9169128435) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137487496192625670897100914688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532617737666283926221 : Int) * (9169128435 : Int) * (137487496192625670897100914688000 : Int) = (26650287706684258897739282638827 : Int) * 5001765973888747645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.lo) - (1 : Rat))) = N3.frac (26650287706684258897739282638827) (137487496192625670897100914688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (505468736002300260651106304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1710829483565 : Int) * (505468736002300260651106304 : Int) = (33836891139792562319140625 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.lo) = N3.frac (33836891139792562319140625) (505468736002300260651106304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137487496192625670897100914688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (505468736002300260651106304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137487496192625670897100914688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((26650287706684258897739282638827 : Int) * 505468736002300260651106304 + (33836891139792562319140625 : Int) * 137487496192625670897100914688000) * (137487496192625670897100914688000 : Int) = (35853922096707835848545532638827 : Int) * 137487496192625670897100914688000 * 505468736002300260651106304 := rfl
  have hBridge57 : ((q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.lo)) = N3.frac (35853922096707835848545532638827) (137487496192625670897100914688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172864655257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73353027481 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.hi) - (1 : Rat)) = N3.frac (73353027481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532617737666283926221 : Int) * (73353027481 : Int) * (5499499847705026835884036587520000 : Int) = (1066011508281902973647237589479301 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.hi) - (1 : Rat))) = N3.frac (1066011508281902973647237589479301) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1710829483567 : Int) * (8592968512039104431068807168 : Int) = (575227149377146013524296875 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.hi) = N3.frac (575227149377146013524296875) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1066011508281902973647237589479301 : Int) * 8592968512039104431068807168 + (575227149377146013524296875 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (1434156883883276422302787589479301 : Int) * 5499499847705026835884036587520000 * 8592968512039104431068807168 := rfl
  have hBridge77 : ((q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.hi)) = N3.frac (1434156883883276422302787589479301) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137487496192625670897100914688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (286730105197 : Int) * 137487496192625670897100914688000 ≤ (35853922096707835848545532638827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121431892560058162954449035722752 rfl
  have hInt80 : (35853922096707835848545532638827 : Int) * 1099511627776 < ((286730105197 : Int)+1) * 137487496192625670897100914688000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16055603632567507942651878965247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.lo))) = N3.frac (286730105197) 1099511627776 := root129_rdn_cert (286730105197 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((286730105201 : Int)-1) * 5499499847705026835884036587520000 < (1434156883883276422302787589479301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4810755848446627110498887664664575 rfl
  have hInt84 : (1434156883883276422302787589479301 : Int) * 1099511627776 ≤ (286730105201 : Int) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688743999258399725385148922855424 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.hi))) = N3.frac (286730105201) 1099511627776 := root129_rup_cert (286730105201 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082F00.g.lo = N3.frac (286730105197) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (286730105197 : Int) * 1099511627776 = (286730105197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.lo))) = q11EdgeS000G024082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082F00.g.hi = N3.frac (286730105201) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (286730105201 : Int) * 1099511627776 = (286730105201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F00AtanValue.hi))) = q11EdgeS000G024082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082F00.l.lo = N3.frac (146608081907) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (146608081907 : Int) * 137438953472 = (146608081907 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.lo) = q11EdgeS000G024082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082F00.l.hi = N3.frac (1172864655257) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172864655257 : Int) * 1099511627776 = (1172864655257 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F00LogValue.hi) = q11EdgeS000G024082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082F00.a.lo = N3.frac (1710829483565) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1710829483565 : Int) * 1099511627776 = (1710829483565 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082F00AtanValue.lo = q11EdgeS000G024082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082F00.a.hi = N3.frac (1710829483567) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1710829483567 : Int) * 1099511627776 = (1710829483567 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082F00AtanValue.hi = q11EdgeS000G024082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082F00_exact : edge (q11EdgeS000G024082X + frequencyEdge 0) q11EdgeS000G024082Y = q11EdgeS000G024082F00 := by
  rw [q11EdgeS000G024082F00U_exact]
  exact q11EdgeS000G024082F00AtU_exact

end Li2Lean.P0.Q11Data
end
