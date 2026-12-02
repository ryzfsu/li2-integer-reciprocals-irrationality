/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082F02U : Rat := ((24553315306310477627941 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082F02LogArgument : Rat := ((603103141705121099904107553487343870023899481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082F02AtanArgument : Rat := ((24553315306310477627941 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082F02U_exact : q11EdgeS001G015082X + frequencyEdge 2 = q11EdgeS001G015082F02U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 2 + (5 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (24553315306310477627941 : Int) * 5009071115120639045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G015082X + frequencyEdge 2) = N3.frac (24553315306310477627941) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082F02U = N3.frac (24553315306310477627941) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24553315306310477627941 : Int) * 5009071115120639045000 = (24553315306310477627941 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X + frequencyEdge 2) = q11EdgeS001G015082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082F02LogArgument_exact : q11EdgeS001G015082F02U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082F02LogArgument := by
  have hBridge1 : q11EdgeS001G015082F02U = N3.frac (24553315306310477627941) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24553315306310477627941 : Int) * (24553315306310477627941 : Int) * (25090793436335922336315924129178512025000000 : Int) = (602865292531100383824685053487343870023899481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082F02U * q11EdgeS001G015082F02U) = N3.frac (602865292531100383824685053487343870023899481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02U ^ 2) = (q11EdgeS001G015082F02U * q11EdgeS001G015082F02U) := pow_two q11EdgeS001G015082F02U
  have hBridge8 : (q11EdgeS001G015082F02U ^ 2) = N3.frac (602865292531100383824685053487343870023899481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((602865292531100383824685053487343870023899481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (603103141705121099904107553487343870023899481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082F02U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (603103141705121099904107553487343870023899481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082F02LogArgument = N3.frac (603103141705121099904107553487343870023899481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (603103141705121099904107553487343870023899481 : Int) * 25090793436335922336315924129178512025000000 = (603103141705121099904107553487343870023899481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082F02U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082F02AtanArgument_exact : q11EdgeS001G015082F02U / q11EdgeS001G015082Y = q11EdgeS001G015082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G015082F02U = N3.frac (24553315306310477627941) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24553315306310477627941 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (24553315306310477627941 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082F02U / q11EdgeS001G015082Y) = N3.frac (24553315306310477627941) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082F02AtanArgument = N3.frac (24553315306310477627941) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24553315306310477627941 : Int) * 487697830650000000000 = (24553315306310477627941 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082F02U / q11EdgeS001G015082Y) = q11EdgeS001G015082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082F02LogK : Int := 5
def q11EdgeS001G015082F02LogDown : Rat := ((206474799317 : Rat) / 274877906944)
def q11EdgeS001G015082F02LogUp : Rat := ((825899197269 : Rat) / 1099511627776)
def q11EdgeS001G015082F02LogY : Rat := ((-68403107627 : Rat) / 481352706261)
theorem q11EdgeS001G015082F02LogK_exact : logRed q11EdgeS001G015082F02LogArgument = q11EdgeS001G015082F02LogK := by
  have hBridge1 : q11EdgeS001G015082F02LogArgument = N3.frac (603103141705121099904107553487343870023899481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (797057714713023097052758979147953919338921 : Int) * 603103141705121099904107553487343870023899481 + (-19158740957453255839727710889679937655394003 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082F02LogArgument.num = (603103141705121099904107553487343870023899481 : Int) ∧ q11EdgeS001G015082F02LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (797057714713023097052758979147953919338921) (-19158740957453255839727710889679937655394003) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 603103141705121099904107553487343870023899481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (603103141705121099904107553487343870023899481 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 603103141705121099904107553487343870023899481 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401452694981374757381054786066856192400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (603103141705121099904107553487343870023899481 : Int) * 1 * (401452694981374757381054786066856192400000000 : Int) = (603103141705121099904107553487343870023899481 : Int) * 25090793436335922336315924129178512025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082F02LogArgument / pow2z (4 : Int)) = N3.frac (603103141705121099904107553487343870023899481) (401452694981374757381054786066856192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (401452694981374757381054786066856192400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401452694981374757381054786066856192399999999 rfl
  have hInt41 : (4 : Int) * 401452694981374757381054786066856192400000000 < (603103141705121099904107553487343870023899481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203498645189864270188103516194606840471698442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G015082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 603103141705121099904107553487343870023899481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G015082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G015082F02LogDown_exact : rdn (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK) = q11EdgeS001G015082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogArgument = N3.frac (603103141705121099904107553487343870023899481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802905389962749514762109572133712384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603103141705121099904107553487343870023899481 : Int) * 1 * (802905389962749514762109572133712384800000000 : Int) = (603103141705121099904107553487343870023899481 : Int) * 25090793436335922336315924129178512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK) = N3.frac (603103141705121099904107553487343870023899481) (802905389962749514762109572133712384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802905389962749514762109572133712384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825899197268 : Int) * 802905389962749514762109572133712384800000000 ≤ (603103141705121099904107553487343870023899481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631964086586002035954443377523165650911584256 rfl
  have hInt18 : (603103141705121099904107553487343870023899481 : Int) * 1099511627776 < ((825899197268 : Int)+1) * 802905389962749514762109572133712384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170941303376747478807666194610546733888415743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK)) = N3.frac (825899197268) 1099511627776 := root129_rdn_cert (825899197268 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F02LogDown = N3.frac (206474799317) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825899197268 : Int) * 274877906944 = (206474799317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK)) = q11EdgeS001G015082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F02LogUp_exact : rup (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK) = q11EdgeS001G015082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogArgument = N3.frac (603103141705121099904107553487343870023899481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802905389962749514762109572133712384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603103141705121099904107553487343870023899481 : Int) * 1 * (802905389962749514762109572133712384800000000 : Int) = (603103141705121099904107553487343870023899481 : Int) * 25090793436335922336315924129178512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK) = N3.frac (603103141705121099904107553487343870023899481) (802905389962749514762109572133712384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802905389962749514762109572133712384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825899197269 : Int)-1) * 802905389962749514762109572133712384800000000 < (603103141705121099904107553487343870023899481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631964086586002035954443377523165650911584255 rfl
  have hInt18 : (603103141705121099904107553487343870023899481 : Int) * 1099511627776 ≤ (825899197269 : Int) * 802905389962749514762109572133712384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170941303376747478807666194610546733888415744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK)) = N3.frac (825899197269) 1099511627776 := root129_rup_cert (825899197269 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F02LogUp = N3.frac (825899197269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825899197269 : Int) * 1099511627776 = (825899197269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082F02LogArgument / pow2z q11EdgeS001G015082F02LogK)) = q11EdgeS001G015082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F02LogY_exact : logCoordinate q11EdgeS001G015082F02LogDown = q11EdgeS001G015082F02LogY := by
  have hBridge1 : q11EdgeS001G015082F02LogDown = N3.frac (206474799317) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206474799317 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68403107627 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082F02LogDown - (1 : Rat)) = N3.frac (-68403107627) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206474799317 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481352706261 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082F02LogDown + (1 : Rat)) = N3.frac (481352706261) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68403107627 : Int) * 274877906944 * (481352706261 : Int) = (-68403107627 : Int) * 274877906944 * (481352706261 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082F02LogDown - (1 : Rat)) / (q11EdgeS001G015082F02LogDown + (1 : Rat))) = N3.frac (-68403107627) (481352706261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082F02LogDown = ((q11EdgeS001G015082F02LogDown - (1 : Rat)) / (q11EdgeS001G015082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082F02LogDown = N3.frac (-68403107627) (481352706261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt23 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68403107627 : Int) * 481352706261 = (-68403107627 : Int) * 481352706261 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082F02LogDown = q11EdgeS001G015082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082F02LogH0 : Rat := ((36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756 : Rat) / 36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055)
def q11EdgeS001G015082F02LogH1 : Rat := ((53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269 : Rat) / 158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455)
def q11EdgeS001G015082F02LogH2 : Rat := ((138832597757839414461886384834261546905177672944322294760998756806369696 : Rat) / 684137185396905050845215373544507738053708676009481775159839508776435855)
def q11EdgeS001G015082F02LogH3 : Rat := ((85709213491751553724405129652166606934231513345 : Rat) / 590535970796090522180919983857509768676373361051)
def q11EdgeS001G015082F02LogH4 : Rat := ((287868396918883616082388 : Rat) / 2548704706072674034601331)
def q11EdgeS001G015082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F02LogP1 : Rat := ((4678985133030945571129 : Rat) / 231700427824788548600121)
def q11EdgeS001G015082F02LogP2 : Rat := ((21892901875124615423490527678686499998334641 : Rat) / 53685088254190047470992725805228160788761214641)
def q11EdgeS001G015082F02LogP3 : Rat := ((102436562392613386441051564237225531041750846340882776014610179689 : Rat) / 12438857916307364560822097700809231600976521381990577730178900159571561)
def q11EdgeS001G015082F02LogP4 : Rat := ((479299152513834902102194913926681870259041987619625257352267758881100658095773420598881 : Rat) / 2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881)
def q11EdgeS001G015082F02LogP5 : Rat := ((2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649 : Rat) / 667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601)
def q11EdgeS001G015082F02LogP6 : Rat := ((10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721 : Rat) / 154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721)
theorem q11EdgeS001G015082F02LogH6_exact : hsum (q11EdgeS001G015082F02LogY ^ 2) 6 0 = q11EdgeS001G015082F02LogH6 := by
  have hBridge1 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt2 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge6 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge8 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082F02LogH5_exact : hsum (q11EdgeS001G015082F02LogY ^ 2) 5 1 = q11EdgeS001G015082F02LogH5 := by
  have hBridge1 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt2 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge6 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge8 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4678985133030945571129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231700427824788548600121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH6)) = q11EdgeS001G015082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 5 0 q11EdgeS001G015082F02LogH6 q11EdgeS001G015082F02LogH5 q11EdgeS001G015082F02LogH6_exact hBridge32
theorem q11EdgeS001G015082F02LogH4_exact : hsum (q11EdgeS001G015082F02LogY ^ 2) 4 2 = q11EdgeS001G015082F02LogH4 := by
  have hBridge1 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt2 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge6 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge8 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogH4 = N3.frac (287868396918883616082388) (2548704706072674034601331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2548704706072674034601331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4678985133030945571129 : Int) * (1 : Int) * (2548704706072674034601331 : Int) = (4678985133030945571129 : Int) * 231700427824788548600121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH5) = N3.frac (4678985133030945571129) (2548704706072674034601331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2548704706072674034601331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2548704706072674034601331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2548704706072674034601331 + (4678985133030945571129 : Int) * 9) * (2548704706072674034601331 : Int) = (287868396918883616082388 : Int) * 9 * 2548704706072674034601331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH5)) = N3.frac (287868396918883616082388) (2548704706072674034601331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2548704706072674034601331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2548704706072674034601331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287868396918883616082388 : Int) * 2548704706072674034601331 = (287868396918883616082388 : Int) * 2548704706072674034601331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH5)) = q11EdgeS001G015082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 4 1 q11EdgeS001G015082F02LogH5 q11EdgeS001G015082F02LogH4 q11EdgeS001G015082F02LogH5_exact hBridge32
theorem q11EdgeS001G015082F02LogH3_exact : hsum (q11EdgeS001G015082F02LogY ^ 2) 3 3 = q11EdgeS001G015082F02LogH3 := by
  have hBridge1 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt2 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge6 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge8 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogH3 = N3.frac (85709213491751553724405129652166606934231513345) (590535970796090522180919983857509768676373361051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F02LogH4 = N3.frac (287868396918883616082388) (2548704706072674034601331) := rfl
  have hInt19 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2548704706072674034601331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (590535970796090522180919983857509768676373361051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4678985133030945571129 : Int) * (287868396918883616082388 : Int) * (590535970796090522180919983857509768676373361051 : Int) = (1346931949452907698559417672522354266178176052 : Int) * 231700427824788548600121 * 2548704706072674034601331 := rfl
  have hBridge23 : ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH4) = N3.frac (1346931949452907698559417672522354266178176052) (590535970796090522180919983857509768676373361051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (590535970796090522180919983857509768676373361051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (590535970796090522180919983857509768676373361051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 590535970796090522180919983857509768676373361051 + (1346931949452907698559417672522354266178176052 : Int) * 7) * (590535970796090522180919983857509768676373361051 : Int) = (85709213491751553724405129652166606934231513345 : Int) * 7 * 590535970796090522180919983857509768676373361051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH4)) = N3.frac (85709213491751553724405129652166606934231513345) (590535970796090522180919983857509768676373361051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (590535970796090522180919983857509768676373361051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (590535970796090522180919983857509768676373361051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85709213491751553724405129652166606934231513345 : Int) * 590535970796090522180919983857509768676373361051 = (85709213491751553724405129652166606934231513345 : Int) * 590535970796090522180919983857509768676373361051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH4)) = q11EdgeS001G015082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 3 2 q11EdgeS001G015082F02LogH4 q11EdgeS001G015082F02LogH3 q11EdgeS001G015082F02LogH4_exact hBridge32
theorem q11EdgeS001G015082F02LogH2_exact : hsum (q11EdgeS001G015082F02LogY ^ 2) 2 4 = q11EdgeS001G015082F02LogH2 := by
  have hBridge1 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt2 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge6 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge8 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogH2 = N3.frac (138832597757839414461886384834261546905177672944322294760998756806369696) (684137185396905050845215373544507738053708676009481775159839508776435855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F02LogH3 = N3.frac (85709213491751553724405129652166606934231513345) (590535970796090522180919983857509768676373361051) := rfl
  have hInt19 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (590535970796090522180919983857509768676373361051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136827437079381010169043074708901547610741735201896355031967901755287171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4678985133030945571129 : Int) * (85709213491751553724405129652166606934231513345 : Int) * (136827437079381010169043074708901547610741735201896355031967901755287171 : Int) = (401032135691680858568662025071999858887187548485187945806171010216505 : Int) * 231700427824788548600121 * 590535970796090522180919983857509768676373361051 := rfl
  have hBridge23 : ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH3) = N3.frac (401032135691680858568662025071999858887187548485187945806171010216505) (136827437079381010169043074708901547610741735201896355031967901755287171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136827437079381010169043074708901547610741735201896355031967901755287171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (684137185396905050845215373544507738053708676009481775159839508776435855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136827437079381010169043074708901547610741735201896355031967901755287171 + (401032135691680858568662025071999858887187548485187945806171010216505 : Int) * 5) * (684137185396905050845215373544507738053708676009481775159839508776435855 : Int) = (138832597757839414461886384834261546905177672944322294760998756806369696 : Int) * 5 * 136827437079381010169043074708901547610741735201896355031967901755287171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH3)) = N3.frac (138832597757839414461886384834261546905177672944322294760998756806369696) (684137185396905050845215373544507738053708676009481775159839508776435855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (684137185396905050845215373544507738053708676009481775159839508776435855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (684137185396905050845215373544507738053708676009481775159839508776435855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138832597757839414461886384834261546905177672944322294760998756806369696 : Int) * 684137185396905050845215373544507738053708676009481775159839508776435855 = (138832597757839414461886384834261546905177672944322294760998756806369696 : Int) * 684137185396905050845215373544507738053708676009481775159839508776435855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH3)) = q11EdgeS001G015082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 2 3 q11EdgeS001G015082F02LogH3 q11EdgeS001G015082F02LogH2 q11EdgeS001G015082F02LogH3_exact hBridge32
theorem q11EdgeS001G015082F02LogH1_exact : hsum (q11EdgeS001G015082F02LogY ^ 2) 1 5 = q11EdgeS001G015082F02LogH1 := by
  have hBridge1 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt2 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge6 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge8 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogH1 = N3.frac (53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269) (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F02LogH2 = N3.frac (138832597757839414461886384834261546905177672944322294760998756806369696) (684137185396905050845215373544507738053708676009481775159839508776435855) := rfl
  have hInt19 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (684137185396905050845215373544507738053708676009481775159839508776435855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4678985133030945571129 : Int) * (138832597757839414461886384834261546905177672944322294760998756806369696 : Int) * (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) = (649595660888996008497530655292216463384313800005964099443638195757713358369561654307838106784 : Int) * 231700427824788548600121 * 684137185396905050845215373544507738053708676009481775159839508776435855 := rfl
  have hBridge23 : ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH2) = N3.frac (649595660888996008497530655292216463384313800005964099443638195757713358369561654307838106784) (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 + (649595660888996008497530655292216463384313800005964099443638195757713358369561654307838106784 : Int) * 3) * (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) = (53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269 : Int) * 3 * 158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH2)) = N3.frac (53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269) (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269 : Int) * 158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 = (53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269 : Int) * 158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH2)) = q11EdgeS001G015082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 1 4 q11EdgeS001G015082F02LogH2 q11EdgeS001G015082F02LogH1 q11EdgeS001G015082F02LogH2_exact hBridge32
theorem q11EdgeS001G015082F02LogH0_exact : hsum (q11EdgeS001G015082F02LogY ^ 2) 0 6 = q11EdgeS001G015082F02LogH0 := by
  have hBridge1 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt2 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge6 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge8 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F02LogH0 = N3.frac (36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756) (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F02LogH1 = N3.frac (53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269) (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455) := rfl
  have hInt19 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4678985133030945571129 : Int) * (53487888509992189657223639113723670837778345465335242940325444648092094654722200423311838686269 : Int) * (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) = (250269035135470190610691758601542424373004495557603021388659428054277663854040030315002706384881892652590711255127701 : Int) * 231700427824788548600121 * 158514878547309580946178325375294363123182094995987836522645419357003143889057916307012001738455 := rfl
  have hBridge23 : ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH1) = N3.frac (250269035135470190610691758601542424373004495557603021388659428054277663854040030315002706384881892652590711255127701) (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 + (250269035135470190610691758601542424373004495557603021388659428054277663854040030315002706384881892652590711255127701 : Int) * 1) * (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) = (36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756 : Int) * 1 * 36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH1)) = N3.frac (36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756) (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756 : Int) * 36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 = (36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756 : Int) * 36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F02LogY ^ 2) * q11EdgeS001G015082F02LogH1)) = q11EdgeS001G015082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 0 5 q11EdgeS001G015082F02LogH1 q11EdgeS001G015082F02LogH0 q11EdgeS001G015082F02LogH1_exact hBridge32
theorem q11EdgeS001G015082F02LogP0_exact : (q11EdgeS001G015082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F02LogP0 := by
  have hBridge1 : q11EdgeS001G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082F02LogP1_exact : (q11EdgeS001G015082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F02LogP1 := by
  have hBridge1 : q11EdgeS001G015082F02LogP1 = N3.frac (4678985133030945571129) (231700427824788548600121) := rfl
  have hBridge2 : q11EdgeS001G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt4 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge8 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge10 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4678985133030945571129 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 1 * 231700427824788548600121 := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogP0 * (q11EdgeS001G015082F02LogY ^ 2)) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4678985133030945571129 : Int) * 231700427824788548600121 = (4678985133030945571129 : Int) * 231700427824788548600121 := rfl
  have hBridge19 : (q11EdgeS001G015082F02LogP0 * (q11EdgeS001G015082F02LogY ^ 2)) = q11EdgeS001G015082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 0 q11EdgeS001G015082F02LogP0 q11EdgeS001G015082F02LogP1 q11EdgeS001G015082F02LogP0_exact hBridge19
theorem q11EdgeS001G015082F02LogP2_exact : (q11EdgeS001G015082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F02LogP2 := by
  have hBridge1 : q11EdgeS001G015082F02LogP2 = N3.frac (21892901875124615423490527678686499998334641) (53685088254190047470992725805228160788761214641) := rfl
  have hBridge2 : q11EdgeS001G015082F02LogP1 = N3.frac (4678985133030945571129) (231700427824788548600121) := rfl
  have hBridge3 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt4 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge8 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge10 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge9.trans hBridge8
  have hInt11 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53685088254190047470992725805228160788761214641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4678985133030945571129 : Int) * (4678985133030945571129 : Int) * (53685088254190047470992725805228160788761214641 : Int) = (21892901875124615423490527678686499998334641 : Int) * 231700427824788548600121 * 231700427824788548600121 := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogP1 * (q11EdgeS001G015082F02LogY ^ 2)) = N3.frac (21892901875124615423490527678686499998334641) (53685088254190047470992725805228160788761214641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53685088254190047470992725805228160788761214641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53685088254190047470992725805228160788761214641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21892901875124615423490527678686499998334641 : Int) * 53685088254190047470992725805228160788761214641 = (21892901875124615423490527678686499998334641 : Int) * 53685088254190047470992725805228160788761214641 := rfl
  have hBridge19 : (q11EdgeS001G015082F02LogP1 * (q11EdgeS001G015082F02LogY ^ 2)) = q11EdgeS001G015082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 1 q11EdgeS001G015082F02LogP1 q11EdgeS001G015082F02LogP2 q11EdgeS001G015082F02LogP1_exact hBridge19
theorem q11EdgeS001G015082F02LogP3_exact : (q11EdgeS001G015082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F02LogP3 := by
  have hBridge1 : q11EdgeS001G015082F02LogP3 = N3.frac (102436562392613386441051564237225531041750846340882776014610179689) (12438857916307364560822097700809231600976521381990577730178900159571561) := rfl
  have hBridge2 : q11EdgeS001G015082F02LogP2 = N3.frac (21892901875124615423490527678686499998334641) (53685088254190047470992725805228160788761214641) := rfl
  have hBridge3 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt4 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge8 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge10 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge9.trans hBridge8
  have hInt11 : (53685088254190047470992725805228160788761214641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12438857916307364560822097700809231600976521381990577730178900159571561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21892901875124615423490527678686499998334641 : Int) * (4678985133030945571129 : Int) * (12438857916307364560822097700809231600976521381990577730178900159571561 : Int) = (102436562392613386441051564237225531041750846340882776014610179689 : Int) * 53685088254190047470992725805228160788761214641 * 231700427824788548600121 := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogP2 * (q11EdgeS001G015082F02LogY ^ 2)) = N3.frac (102436562392613386441051564237225531041750846340882776014610179689) (12438857916307364560822097700809231600976521381990577730178900159571561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12438857916307364560822097700809231600976521381990577730178900159571561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12438857916307364560822097700809231600976521381990577730178900159571561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102436562392613386441051564237225531041750846340882776014610179689 : Int) * 12438857916307364560822097700809231600976521381990577730178900159571561 = (102436562392613386441051564237225531041750846340882776014610179689 : Int) * 12438857916307364560822097700809231600976521381990577730178900159571561 := rfl
  have hBridge19 : (q11EdgeS001G015082F02LogP2 * (q11EdgeS001G015082F02LogY ^ 2)) = q11EdgeS001G015082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 2 q11EdgeS001G015082F02LogP2 q11EdgeS001G015082F02LogP3 q11EdgeS001G015082F02LogP2_exact hBridge19
theorem q11EdgeS001G015082F02LogP4_exact : (q11EdgeS001G015082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F02LogP4 := by
  have hBridge1 : q11EdgeS001G015082F02LogP4 = N3.frac (479299152513834902102194913926681870259041987619625257352267758881100658095773420598881) (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881) := rfl
  have hBridge2 : q11EdgeS001G015082F02LogP3 = N3.frac (102436562392613386441051564237225531041750846340882776014610179689) (12438857916307364560822097700809231600976521381990577730178900159571561) := rfl
  have hBridge3 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt4 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge8 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge10 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge9.trans hBridge8
  have hInt11 : (12438857916307364560822097700809231600976521381990577730178900159571561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102436562392613386441051564237225531041750846340882776014610179689 : Int) * (4678985133030945571129 : Int) * (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 : Int) = (479299152513834902102194913926681870259041987619625257352267758881100658095773420598881 : Int) * 12438857916307364560822097700809231600976521381990577730178900159571561 * 231700427824788548600121 := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogP3 * (q11EdgeS001G015082F02LogY ^ 2)) = N3.frac (479299152513834902102194913926681870259041987619625257352267758881100658095773420598881) (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (479299152513834902102194913926681870259041987619625257352267758881100658095773420598881 : Int) * 2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 = (479299152513834902102194913926681870259041987619625257352267758881100658095773420598881 : Int) * 2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 := rfl
  have hBridge19 : (q11EdgeS001G015082F02LogP3 * (q11EdgeS001G015082F02LogY ^ 2)) = q11EdgeS001G015082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 3 q11EdgeS001G015082F02LogP3 q11EdgeS001G015082F02LogP4 q11EdgeS001G015082F02LogP3_exact hBridge19
theorem q11EdgeS001G015082F02LogP5_exact : (q11EdgeS001G015082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F02LogP5 := by
  have hBridge1 : q11EdgeS001G015082F02LogP5 = N3.frac (2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649) (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601) := rfl
  have hBridge2 : q11EdgeS001G015082F02LogP4 = N3.frac (479299152513834902102194913926681870259041987619625257352267758881100658095773420598881) (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881) := rfl
  have hBridge3 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt4 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge8 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge10 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge9.trans hBridge8
  have hInt11 : (2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (479299152513834902102194913926681870259041987619625257352267758881100658095773420598881 : Int) * (4678985133030945571129 : Int) * (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 : Int) = (2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649 : Int) * 2882088700860174199021424097732624784057856272654324300411734897400057161619234841945672758881 * 231700427824788548600121 := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogP4 * (q11EdgeS001G015082F02LogY ^ 2)) = N3.frac (2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649) (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649 : Int) * 667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 = (2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649 : Int) * 667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 := rfl
  have hBridge19 : (q11EdgeS001G015082F02LogP4 * (q11EdgeS001G015082F02LogY ^ 2)) = q11EdgeS001G015082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 4 q11EdgeS001G015082F02LogP4 q11EdgeS001G015082F02LogP5 q11EdgeS001G015082F02LogP4_exact hBridge19
theorem q11EdgeS001G015082F02LogP6_exact : (q11EdgeS001G015082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F02LogP6 := by
  have hBridge1 : q11EdgeS001G015082F02LogP6 = N3.frac (10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721) (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721) := rfl
  have hBridge2 : q11EdgeS001G015082F02LogP5 = N3.frac (2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649) (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601) := rfl
  have hBridge3 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hInt4 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge8 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge10 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge9.trans hBridge8
  have hInt11 : (667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2242633608886565269768866746050725347298632485402052571665840438437618226048548446987631621517583305763306649 : Int) * (4678985133030945571129 : Int) * (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 : Int) = (10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721 : Int) * 667781185018291385726918327479590897249025829905928704950712261397690815846497604103639627082473504450893176520424601 * 231700427824788548600121 := rfl
  have hBridge15 : (q11EdgeS001G015082F02LogP5 * (q11EdgeS001G015082F02LogY ^ 2)) = N3.frac (10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721) (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721 : Int) * 154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 = (10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721 : Int) * 154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 := rfl
  have hBridge19 : (q11EdgeS001G015082F02LogP5 * (q11EdgeS001G015082F02LogY ^ 2)) = q11EdgeS001G015082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02LogY ^ 2) 5 q11EdgeS001G015082F02LogP5 q11EdgeS001G015082F02LogP6 q11EdgeS001G015082F02LogP5_exact hBridge19
def q11EdgeS001G015082F02LogPositive : QI := ⟨((3495993148723 : Rat) / 1099511627776), ((109249785899 : Rat) / 34359738368)⟩
theorem q11EdgeS001G015082F02LogPositive_exact : logPos q11EdgeS001G015082F02LogArgument q11EdgeS001G015082F02LogK = q11EdgeS001G015082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082F02LogArgument q11EdgeS001G015082F02LogK q11EdgeS001G015082F02LogDown q11EdgeS001G015082F02LogUp q11EdgeS001G015082F02LogY q11EdgeS001G015082F02LogH0 q11EdgeS001G015082F02LogP6 q11EdgeS001G015082F02LogPositive
    q11EdgeS001G015082F02LogDown_exact q11EdgeS001G015082F02LogUp_exact q11EdgeS001G015082F02LogY_exact q11EdgeS001G015082F02LogH0_exact q11EdgeS001G015082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F02LogDown = N3.frac (206474799317) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G015082F02LogUp = N3.frac (825899197269) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082F02LogY = N3.frac (-68403107627) (481352706261) := rfl
  have hBridge7 : q11EdgeS001G015082F02LogH0 = N3.frac (36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756) (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055) := rfl
  have hBridge8 : q11EdgeS001G015082F02LogP6 = N3.frac (10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721) (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206474799317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206474799316 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481352706261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481352706260 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68403107627 : Int) * 1 < (0 : Int) * 481352706261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68403107626 rfl
  have hBridge16 : q11EdgeS001G015082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082F02LogY) = N3.frac (68403107627) (481352706261) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68403107627) (481352706261))
  have hInt18 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68403107627 : Int) * (36978234211141496405591199769979041773069425140383681793677833804927272535411408256015182195920924637451715419878480756 : Int) * (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 : Int) = (-2529426134601125221157488482429934037937596798020684569807465273922659146147307727659842877893593208356965644881723214413916326012 : Int) * 481352706261 * 36727965176006026214980508011377499348696420644826078772289174376872994871557368225700179489536042744799124708623353055 := rfl
  have hBridge22 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0) = N3.frac (-2529426134601125221157488482429934037937596798020684569807465273922659146147307727659842877893593208356965644881723214413916326012) (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2529426134601125221157488482429934037937596798020684569807465273922659146147307727659842877893593208356965644881723214413916326012 : Int) * (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 : Int) = (-5058852269202250442314976964859868075875193596041369139614930547845318292294615455319685755787186416713931289763446428827832652024 : Int) * 1 * 17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) = N3.frac (-5058852269202250442314976964859868075875193596041369139614930547845318292294615455319685755787186416713931289763446428827832652024) (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74477387133990657840937236683782111333368065955136162746179209614955925072024790926641583942059474177437167884974050721536691615363173651507554230950181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68403107627 : Int) * (10493249314815775158542747023077563903156198611503916570090323727418900062918227380128899148534913425882427008703730678544868136721 : Int) * (74477387133990657840937236683782111333368065955136162746179209614955925072024790926641583942059474177437167884974050721536691615363173651507554230950181 : Int) = (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067 : Int) * 481352706261 * 154725186262082391257054099880121981208216639504653828279225588136774796833336112902502013719865633406353464160053556602967789988883079976721 := rfl
  have hBridge32 : ((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) = N3.frac (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067) (74477387133990657840937236683782111333368065955136162746179209614955925072024790926641583942059474177437167884974050721536691615363173651507554230950181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481352706261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68403107627 : Int) * (-68403107627 : Int) * (231700427824788548600121 : Int) = (4678985133030945571129 : Int) * 481352706261 * 481352706261 := rfl
  have hBridge37 : (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) = N3.frac (4678985133030945571129) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082F02LogY ^ 2) = (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogY) := pow_two q11EdgeS001G015082F02LogY
  have hBridge39 : (q11EdgeS001G015082F02LogY ^ 2) = N3.frac (4678985133030945571129) (231700427824788548600121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231700427824788548600121 - (4678985133030945571129 : Int) * 1) * (231700427824788548600121 : Int) = (227021442691757603028992 : Int) * 1 * 231700427824788548600121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2)) = N3.frac (227021442691757603028992) (231700427824788548600121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74477387133990657840937236683782111333368065955136162746179209614955925072024790926641583942059474177437167884974050721536691615363173651507554230950181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231700427824788548600121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (72973382197882160881027243672433831447082994632595872713979726316298365990777254210989943158403167420039830684368113203120432685460090997726399652954112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227021442691757603028992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067 : Int) * 231700427824788548600121 * (72973382197882160881027243672433831447082994632595872713979726316298365990777254210989943158403167420039830684368113203120432685460090997726399652954112 : Int) = (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067 : Int) * 74477387133990657840937236683782111333368065955136162746179209614955925072024790926641583942059474177437167884974050721536691615363173651507554230950181 * (227021442691757603028992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))) = N3.frac (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067) (72973382197882160881027243672433831447082994632595872713979726316298365990777254210989943158403167420039830684368113203120432685460090997726399652954112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72973382197882160881027243672433831447082994632595872713979726316298365990777254210989943158403167420039830684368113203120432685460090997726399652954112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067 : Int) * (36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 : Int) = (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067 : Int) * 1 * 72973382197882160881027243672433831447082994632595872713979726316298365990777254210989943158403167420039830684368113203120432685460090997726399652954112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2)))) = N3.frac (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067) (36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G015082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G015082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G015082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825899197269 : Int) * 274877906944 - (206474799317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G015082F02LogUp - q11EdgeS001G015082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825899197268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206474799317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (825899197268 : Int) = (1 : Int) * 1099511627776 * (206474799317 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082F02LogUp - q11EdgeS001G015082F02LogDown) / q11EdgeS001G015082F02LogDown) = N3.frac (1) (825899197268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2006768010441759424228249200991930364794782352396386499634442473698205064746374490802223436856087104051095343820123113085811898850152502437475990456238080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5058852269202250442314976964859868075875193596041369139614930547845318292294615455319685755787186416713931289763446428827832652024 : Int) * 36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 - (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067 : Int) * 17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355) * (2006768010441759424228249200991930364794782352396386499634442473698205064746374490802223436856087104051095343820123113085811898850152502437475990456238080 : Int) = (-574233970298860699863410622026338017995602087819681230295810107749336552942270552053011220042351750058677111865570862551375999032274025780671654622648589 : Int) * 17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 * 36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) = N3.frac (-574233970298860699863410622026338017995602087819681230295810107749336552942270552053011220042351750058677111865570862551375999032274025780671654622648589) (2006768010441759424228249200991930364794782352396386499634442473698205064746374490802223436856087104051095343820123113085811898850152502437475990456238080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2006768010441759424228249200991930364794782352396386499634442473698205064746374490802223436856087104051095343820123113085811898850152502437475990456238080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38276062210879505619587883014525039001365325019767503731430863832439519209792604270977467286226026612302691341783964406696546532633829163312454041600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-574233970298860699863410622026338017995602087819681230295810107749336552942270552053011220042351750058677111865570862551375999032274025780671654622648589 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2006768010441759424228249200991930364794782352396386499634442473698205064746374490802223436856087104051095343820123113085811898850152502437475990456238080) * (38276062210879505619587883014525039001365325019767503731430863832439519209792604270977467286226026612302691341783964406696546532633829163312454041600000000000000000000 : Int) = (121702079240400723810625167203608026198994037642337549817303522103957858031028852688772206483787662019500612858269562440023732303604304299607680098810955136598698683111 : Int) * 2006768010441759424228249200991930364794782352396386499634442473698205064746374490802223436856087104051095343820123113085811898850152502437475990456238080 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) + ((q11EdgeS001G015082F02LogK : Rat) * L2.lo)) = N3.frac (121702079240400723810625167203608026198994037642337549817303522103957858031028852688772206483787662019500612858269562440023732303604304299607680098810955136598698683111) (38276062210879505619587883014525039001365325019767503731430863832439519209792604270977467286226026612302691341783964406696546532633829163312454041600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5058852269202250442314976964859868075875193596041369139614930547845318292294615455319685755787186416713931289763446428827832652024 : Int) * 36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 + (717770862238287473847232513099808456436563658614890365475917103037906831917752579183015329590262342437762942124332955360926354904649513871067 : Int) * 17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355) * (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 : Int) = (-191411323406635301672399666634380813851541052537219742616057389182328557202700266847352812110740021267916084732472312972566457980857375580386736032277073 : Int) * 17679105432930265901825378110641150689977786979911063704710158460381154412112113291155673248881619706509633261319884076768311977355 * 36486691098941080440513621836216915723541497316297936356989863158149182995388627105494971579201583710019915342184056601560216342730045498863199826477056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) = N3.frac (-191411323406635301672399666634380813851541052537219742616057389182328557202700266847352812110740021267916084732472312972566457980857375580386736032277073) (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825899197268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-191411323406635301672399666634380813851541052537219742616057389182328557202700266847352812110740021267916084732472312972566457980857375580386736032277073 : Int) * 825899197268 + (1 : Int) * 668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360) * (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 : Int) = (-191411323405825369089391971557080291764201980411296943362242214487925328064072909301808837360116442146328792730179321045459015592545577678393511311401553 : Int) * 668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 * 825899197268 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) + ((q11EdgeS001G015082F02LogUp - q11EdgeS001G015082F02LogDown) / q11EdgeS001G015082F02LogDown)) = N3.frac (-191411323405825369089391971557080291764201980411296943362242214487925328064072909301808837360116442146328792730179321045459015592545577678393511311401553) (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12758687403626501873195961004841679667121775006589167910476954610813173069930868090325822428742008870767563780594654802232182177544609721104151347200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-191411323405825369089391971557080291764201980411296943362242214487925328064072909301808837360116442146328792730179321045459015592545577678393511311401553 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360) * (12758687403626501873195961004841679667121775006589167910476954610813173069930868090325822428742008870767563780594654802232182177544609721104151347200000000000000000000 : Int) = (40567359747317670575000593272475118152656275388929602202698391442181448926197239865399525913130066366587928659330727705578935528901082722817683655721247972983635161523 : Int) * 668922670147253141409416400330643454931594117465462166544814157899401688248791496934074478952029034683698447940041037695270632950050834145825330152079360 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) + ((q11EdgeS001G015082F02LogUp - q11EdgeS001G015082F02LogDown) / q11EdgeS001G015082F02LogDown)) + ((q11EdgeS001G015082F02LogK : Rat) * L2.hi)) = N3.frac (40567359747317670575000593272475118152656275388929602202698391442181448926197239865399525913130066366587928659330727705578935528901082722817683655721247972983635161523) (12758687403626501873195961004841679667121775006589167910476954610813173069930868090325822428742008870767563780594654802232182177544609721104151347200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38276062210879505619587883014525039001365325019767503731430863832439519209792604270977467286226026612302691341783964406696546532633829163312454041600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495993148723 : Int) * 38276062210879505619587883014525039001365325019767503731430863832439519209792604270977467286226026612302691341783964406696546532633829163312454041600000000000000000000 ≤ (121702079240400723810625167203608026198994037642337549817303522103957858031028852688772206483787662019500612858269562440023732303604304299607680098810955136598698683111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6661781376462990664070663606846309957889105832249607826606943099756714760829286899500957189171624895051078828946017814214561224505146061302575466143621150723209691136 rfl
  have hInt115 : (121702079240400723810625167203608026198994037642337549817303522103957858031028852688772206483787662019500612858269562440023732303604304299607680098810955136598698683111 : Int) * 1099511627776 < ((3495993148723 : Int)+1) * 38276062210879505619587883014525039001365325019767503731430863832439519209792604270977467286226026612302691341783964406696546532633829163312454041600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31614280834416514955517219407678729043476219187517895904823920732682804448963317371476510097054401717251612512837946592481985308128683102009878575456378849276790308863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) + ((q11EdgeS001G015082F02LogK : Rat) * L2.lo))) = N3.frac (3495993148723) 1099511627776 := root129_rdn_cert (3495993148723 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12758687403626501873195961004841679667121775006589167910476954610813173069930868090325822428742008870767563780594654802232182177544609721104151347200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495993148768 : Int)-1) * 12758687403626501873195961004841679667121775006589167910476954610813173069930868090325822428742008870767563780594654802232182177544609721104151347200000000000000000000 < (40567359747317670575000593272475118152656275388929602202698391442181448926197239865399525913130066366587928659330727705578935528901082722817683655721247972983635161523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9757885203668730241822824702812801787527112058260955524069150083191071935855753697644967130262097762279816550612848743630177563081813326846665182977167855862413262847 rfl
  have hInt119 : (40567359747317670575000593272475118152656275388929602202698391442181448926197239865399525913130066366587928659330727705578935528901082722817683655721247972983635161523 : Int) * 1099511627776 ≤ (3495993148768 : Int) * 12758687403626501873195961004841679667121775006589167910476954610813173069930868090325822428742008870767563780594654802232182177544609721104151347200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000802199957771631373136302028877879594662948328212386407804527622101134075114392680855298479911108487747229981806058602004614462796394257486164222832144137586737152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) + ((q11EdgeS001G015082F02LogUp - q11EdgeS001G015082F02LogDown) / q11EdgeS001G015082F02LogDown)) + ((q11EdgeS001G015082F02LogK : Rat) * L2.hi))) = N3.frac (3495993148768) 1099511627776 := root129_rup_cert (3495993148768 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082F02LogPositive.lo = N3.frac (3495993148723) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G015082F02LogPositive.hi = N3.frac (109249785899) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495993148723 : Int) * 1099511627776 = (3495993148723 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) + ((q11EdgeS001G015082F02LogK : Rat) * L2.lo))) = q11EdgeS001G015082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495993148768 : Int) * 34359738368 = (109249785899 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082F02LogY * q11EdgeS001G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F02LogY) * q11EdgeS001G015082F02LogP6) / ((1 : Rat) - (q11EdgeS001G015082F02LogY ^ 2))))) + ((q11EdgeS001G015082F02LogUp - q11EdgeS001G015082F02LogDown) / q11EdgeS001G015082F02LogDown)) + ((q11EdgeS001G015082F02LogK : Rat) * L2.hi))) = q11EdgeS001G015082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082F02LogValue : QI := ⟨((3495993148723 : Rat) / 1099511627776), ((109249785899 : Rat) / 34359738368)⟩
theorem q11EdgeS001G015082F02LogValue_exact : logI q11EdgeS001G015082F02LogArgument = q11EdgeS001G015082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082F02LogArgument q11EdgeS001G015082F02LogK q11EdgeS001G015082F02LogPositive q11EdgeS001G015082F02LogValue q11EdgeS001G015082F02LogK_exact q11EdgeS001G015082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F02LogArgument = N3.frac (603103141705121099904107553487343870023899481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (603103141705121099904107553487343870023899481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603103141705121099904107553487343870023899480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F02LogPositive.lo = N3.frac (3495993148723) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082F02LogPositive.hi = N3.frac (109249785899) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G015082F02LogValue.lo = N3.frac (3495993148723) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082F02LogValue.hi = N3.frac (109249785899) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495993148723 : Int) * 1099511627776 = (3495993148723 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082F02LogPositive.lo = q11EdgeS001G015082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109249785899 : Int) * 34359738368 = (109249785899 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G015082F02LogPositive.hi = q11EdgeS001G015082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082F02AtanMagnitude : Rat := ((24553315306310477627941 : Rat) / 487697830650000000000)
def q11EdgeS001G015082F02AtanReduced : Rat := ((487697830650000000000 : Rat) / 24553315306310477627941)
def q11EdgeS001G015082F02AtanRatio : Rat := ((487697830650000000000 : Rat) / 24553315306310477627941)
def q11EdgeS001G015082F02AtanDown : Rat := ((21839390279 : Rat) / 1099511627776)
def q11EdgeS001G015082F02AtanUp : Rat := ((2729923785 : Rat) / 137438953472)
def q11EdgeS001G015082F02AtanIndex : Nat := 0
theorem q11EdgeS001G015082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082F02AtanArgument = q11EdgeS001G015082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082F02AtanArgument = N3.frac (24553315306310477627941) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (24553315306310477627941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24553315306310477627941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082F02AtanMagnitude = N3.frac (24553315306310477627941) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24553315306310477627941 : Int) * 487697830650000000000 = (24553315306310477627941 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082F02AtanArgument = q11EdgeS001G015082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082F02AtanMagnitude = q11EdgeS001G015082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G015082F02AtanMagnitude = N3.frac (24553315306310477627941) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (24553315306310477627941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24065617475660477627940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (24553315306310477627941 : Int) = (487697830650000000000 : Int) * 1 * (24553315306310477627941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082F02AtanMagnitude) = N3.frac (487697830650000000000) (24553315306310477627941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082F02AtanReduced = N3.frac (487697830650000000000) (24553315306310477627941) := rfl
  have hInt14 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 24553315306310477627941 = (487697830650000000000 : Int) * 24553315306310477627941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082F02AtanMagnitude) = q11EdgeS001G015082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082F02AtanIndex_exact : atIdx q11EdgeS001G015082F02AtanReduced = q11EdgeS001G015082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G015082F02AtanReduced = N3.frac (487697830650000000000) (24553315306310477627941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24553315306310477627941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24553315306310477627940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (487697830650000000000 : Int) * 8 < (1 : Int) * 24553315306310477627941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20651732661110477627940 rfl
  have hBridge13 : q11EdgeS001G015082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082F02AtanIndex]
theorem q11EdgeS001G015082F02AtanRatio_exact : (q11EdgeS001G015082F02AtanReduced - (q11EdgeS001G015082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082F02AtanReduced * ((q11EdgeS001G015082F02AtanIndex : Rat) / 4)) = q11EdgeS001G015082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G015082F02AtanReduced = N3.frac (487697830650000000000) (24553315306310477627941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 1 - (0 : Int) * 24553315306310477627941) * (24553315306310477627941 : Int) = (487697830650000000000 : Int) * 24553315306310477627941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082F02AtanReduced - ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (487697830650000000000) (24553315306310477627941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24553315306310477627941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082F02AtanReduced * ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082F02AtanReduced * ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (487697830650000000000 : Int) * 1 * (24553315306310477627941 : Int) = (487697830650000000000 : Int) * 24553315306310477627941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F02AtanReduced - ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F02AtanReduced * ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (487697830650000000000) (24553315306310477627941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082F02AtanRatio = N3.frac (487697830650000000000) (24553315306310477627941) := rfl
  have hInt35 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24553315306310477627941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (487697830650000000000 : Int) * 24553315306310477627941 = (487697830650000000000 : Int) * 24553315306310477627941 := rfl
  have hBridge38 : ((q11EdgeS001G015082F02AtanReduced - ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F02AtanReduced * ((q11EdgeS001G015082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082F02AtanDown_exact : rdn q11EdgeS001G015082F02AtanRatio = q11EdgeS001G015082F02AtanDown := by
  have hBridge1 : q11EdgeS001G015082F02AtanRatio = N3.frac (487697830650000000000) (24553315306310477627941) := rfl
  have hInt2 : 0 < (24553315306310477627941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21839390279 : Int) * 24553315306310477627941 ≤ (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22946531670898345814461 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 < ((21839390279 : Int)+1) * 24553315306310477627941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1606783635412131813479 rfl
  have hBridge5 : (rdn q11EdgeS001G015082F02AtanRatio) = N3.frac (21839390279) 1099511627776 := root129_rdn_cert (21839390279 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21839390279 : Int) * 1099511627776 = (21839390279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082F02AtanRatio) = q11EdgeS001G015082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082F02AtanUp_exact : rup q11EdgeS001G015082F02AtanRatio = q11EdgeS001G015082F02AtanUp := by
  have hBridge1 : q11EdgeS001G015082F02AtanRatio = N3.frac (487697830650000000000) (24553315306310477627941) := rfl
  have hInt2 : 0 < (24553315306310477627941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21839390280 : Int)-1) * 24553315306310477627941 < (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22946531670898345814460 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 ≤ (21839390280 : Int) * 24553315306310477627941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1606783635412131813480 rfl
  have hBridge5 : (rup q11EdgeS001G015082F02AtanRatio) = N3.frac (21839390280) 1099511627776 := root129_rup_cert (21839390280 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F02AtanUp = N3.frac (2729923785) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21839390280 : Int) * 137438953472 = (2729923785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082F02AtanRatio) = q11EdgeS001G015082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082F02AtanH0 : Rat := ((1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G015082F02AtanH1 : Rat := ((352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G015082F02AtanH2 : Rat := ((174868581280673330977493675263778945870468458872331177002601648954546352899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G015082F02AtanH3 : Rat := ((144644277610771837689845317071470224538263290032095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G015082F02AtanH4 : Rat := ((13293891385051094604487367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G015082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F02AtanP1 : Rat := ((476958967758479697841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082F02AtanP2 : Rat := ((227489856925234475920722432530974660061281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082F02AtanP3 : Rat := ((108503327334584069810478311938126410262528911493235103423394321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082F02AtanP4 : Rat := ((51751635003863652242940062617176180728747851177032772690875912337976916282675360961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082F02AtanP5 : Rat := ((24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082F02AtanP6 : Rat := ((11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082F02AtanH6_exact : hsum (-q11EdgeS001G015082F02AtanDown ^ 2) 6 0 = q11EdgeS001G015082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge8 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (-476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082F02AtanH5_exact : hsum (-q11EdgeS001G015082F02AtanDown ^ 2) 5 1 = q11EdgeS001G015082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge8 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (-476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-476958967758479697841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH6)) = q11EdgeS001G015082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F02AtanDown ^ 2) 5 0 q11EdgeS001G015082F02AtanH6 q11EdgeS001G015082F02AtanH5 q11EdgeS001G015082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0016c8fcdd178ed : q11EdgeS001G015082F02AtanH4 = N3.frac (13293891385051094604487367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanH4_exact : hsum (-q11EdgeS001G015082F02AtanDown ^ 2) 4 2 = q11EdgeS001G015082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge8 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (-476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F02AtanH4 = N3.frac (13293891385051094604487367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0016c8fcdd178ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-476958967758479697841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-476958967758479697841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH5) = N3.frac (-476958967758479697841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-476958967758479697841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293891385051094604487367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH5)) = N3.frac (13293891385051094604487367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293891385051094604487367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293891385051094604487367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH5)) = q11EdgeS001G015082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F02AtanDown ^ 2) 4 1 q11EdgeS001G015082F02AtanH5 q11EdgeS001G015082F02AtanH4 q11EdgeS001G015082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7817895340499fc : q11EdgeS001G015082F02AtanH3 = N3.frac (144644277610771837689845317071470224538263290032095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanH3_exact : hsum (-q11EdgeS001G015082F02AtanDown ^ 2) 3 3 = q11EdgeS001G015082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge8 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (-476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F02AtanH3 = N3.frac (144644277610771837689845317071470224538263290032095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7817895340499fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F02AtanH4 = N3.frac (13293891385051094604487367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0016c8fcdd178ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-476958967758479697841 : Int) * (13293891385051094604487367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6340640712507316045640195348827772524861674647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH4) = N3.frac (-6340640712507316045640195348827772524861674647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6340640712507316045640195348827772524861674647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144644277610771837689845317071470224538263290032095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH4)) = N3.frac (144644277610771837689845317071470224538263290032095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144644277610771837689845317071470224538263290032095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144644277610771837689845317071470224538263290032095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH4)) = q11EdgeS001G015082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F02AtanDown ^ 2) 3 2 q11EdgeS001G015082F02AtanH4 q11EdgeS001G015082F02AtanH3 q11EdgeS001G015082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdec5d10eb8bae45 : q11EdgeS001G015082F02AtanH2 = N3.frac (174868581280673330977493675263778945870468458872331177002601648954546352899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanH2_exact : hsum (-q11EdgeS001G015082F02AtanDown ^ 2) 2 4 = q11EdgeS001G015082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge8 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (-476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F02AtanH2 = N3.frac (174868581280673330977493675263778945870468458872331177002601648954546352899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdec5d10eb8bae45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F02AtanH3 = N3.frac (144644277610771837689845317071470224538263290032095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7817895340499fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-476958967758479697841 : Int) * (144644277610771837689845317071470224538263290032095 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-9855626477343530250555461953997439290489383671019970287472994684600985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH3) = N3.frac (-9855626477343530250555461953997439290489383671019970287472994684600985) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-9855626477343530250555461953997439290489383671019970287472994684600985 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174868581280673330977493675263778945870468458872331177002601648954546352899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH3)) = N3.frac (174868581280673330977493675263778945870468458872331177002601648954546352899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174868581280673330977493675263778945870468458872331177002601648954546352899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174868581280673330977493675263778945870468458872331177002601648954546352899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH3)) = q11EdgeS001G015082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F02AtanDown ^ 2) 2 3 q11EdgeS001G015082F02AtanH3 q11EdgeS001G015082F02AtanH2 q11EdgeS001G015082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee14d0844c2a155a : q11EdgeS001G015082F02AtanH1 = N3.frac (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanH1_exact : hsum (-q11EdgeS001G015082F02AtanDown ^ 2) 1 5 = q11EdgeS001G015082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge8 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (-476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F02AtanH1 = N3.frac (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee14d0844c2a155a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F02AtanH2 = N3.frac (174868581280673330977493675263778945870468458872331177002601648954546352899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdec5d10eb8bae45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-476958967758479697841 : Int) * (174868581280673330977493675263778945870468458872331177002601648954546352899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-83405138021019757699123940495681846524287182785479474475661725526074245202257166623062074391059 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH2) = N3.frac (-83405138021019757699123940495681846524287182785479474475661725526074245202257166623062074391059) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-83405138021019757699123940495681846524287182785479474475661725526074245202257166623062074391059 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH2)) = N3.frac (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH2)) = q11EdgeS001G015082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F02AtanDown ^ 2) 1 4 q11EdgeS001G015082F02AtanH2 q11EdgeS001G015082F02AtanH1 q11EdgeS001G015082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_be79e5f4c8227399 : q11EdgeS001G015082F02AtanH0 = N3.frac (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanH0_exact : hsum (-q11EdgeS001G015082F02AtanDown ^ 2) 0 6 = q11EdgeS001G015082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge8 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (-476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F02AtanH0 = N3.frac (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be79e5f4c8227399
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F02AtanH1 = N3.frac (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee14d0844c2a155a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-476958967758479697841 : Int) * (352354455788929143837479457577480417062921959006062227566786203565140180508603433587165682270143981 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-168058617518188515640635588260685628379472356149127494949455138214380358033112069369361378281506625542891044644444845021 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH1) = N3.frac (-168058617518188515640635588260685628379472356149127494949455138214380358033112069369361378281506625542891044644444845021) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-168058617518188515640635588260685628379472356149127494949455138214380358033112069369361378281506625542891044644444845021 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH1)) = N3.frac (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F02AtanDown ^ 2)) * q11EdgeS001G015082F02AtanH1)) = q11EdgeS001G015082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F02AtanDown ^ 2) 0 5 q11EdgeS001G015082F02AtanH1 q11EdgeS001G015082F02AtanH0 q11EdgeS001G015082F02AtanH1_exact hBridge33
theorem q11EdgeS001G015082F02AtanP0_exact : (q11EdgeS001G015082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4521e2a9bf60a9df : q11EdgeS001G015082F02AtanP1 = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanP1_exact : (q11EdgeS001G015082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G015082F02AtanP1 = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4521e2a9bf60a9df
  have hBridge2 : q11EdgeS001G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge10 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (476958967758479697841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02AtanP0 * (q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476958967758479697841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (476958967758479697841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F02AtanP0 * (q11EdgeS001G015082F02AtanDown ^ 2)) = q11EdgeS001G015082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02AtanDown ^ 2) 0 q11EdgeS001G015082F02AtanP0 q11EdgeS001G015082F02AtanP1 q11EdgeS001G015082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_09fd67e52e9b130a : q11EdgeS001G015082F02AtanP2 = N3.frac (227489856925234475920722432530974660061281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanP2_exact : (q11EdgeS001G015082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G015082F02AtanP2 = N3.frac (227489856925234475920722432530974660061281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09fd67e52e9b130a
  have hBridge2 : q11EdgeS001G015082F02AtanP1 = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4521e2a9bf60a9df
  have hBridge3 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge10 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476958967758479697841 : Int) * (476958967758479697841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (227489856925234475920722432530974660061281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02AtanP1 * (q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (227489856925234475920722432530974660061281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227489856925234475920722432530974660061281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (227489856925234475920722432530974660061281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F02AtanP1 * (q11EdgeS001G015082F02AtanDown ^ 2)) = q11EdgeS001G015082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02AtanDown ^ 2) 1 q11EdgeS001G015082F02AtanP1 q11EdgeS001G015082F02AtanP2 q11EdgeS001G015082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f197186fcf380ba : q11EdgeS001G015082F02AtanP3 = N3.frac (108503327334584069810478311938126410262528911493235103423394321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanP3_exact : (q11EdgeS001G015082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G015082F02AtanP3 = N3.frac (108503327334584069810478311938126410262528911493235103423394321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f197186fcf380ba
  have hBridge2 : q11EdgeS001G015082F02AtanP2 = N3.frac (227489856925234475920722432530974660061281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09fd67e52e9b130a
  have hBridge3 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge10 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227489856925234475920722432530974660061281 : Int) * (476958967758479697841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (108503327334584069810478311938126410262528911493235103423394321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02AtanP2 * (q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (108503327334584069810478311938126410262528911493235103423394321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108503327334584069810478311938126410262528911493235103423394321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (108503327334584069810478311938126410262528911493235103423394321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F02AtanP2 * (q11EdgeS001G015082F02AtanDown ^ 2)) = q11EdgeS001G015082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02AtanDown ^ 2) 2 q11EdgeS001G015082F02AtanP2 q11EdgeS001G015082F02AtanP3 q11EdgeS001G015082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_17d318ebe2a7cec1 : q11EdgeS001G015082F02AtanP4 = N3.frac (51751635003863652242940062617176180728747851177032772690875912337976916282675360961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanP4_exact : (q11EdgeS001G015082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G015082F02AtanP4 = N3.frac (51751635003863652242940062617176180728747851177032772690875912337976916282675360961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17d318ebe2a7cec1
  have hBridge2 : q11EdgeS001G015082F02AtanP3 = N3.frac (108503327334584069810478311938126410262528911493235103423394321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f197186fcf380ba
  have hBridge3 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge10 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108503327334584069810478311938126410262528911493235103423394321 : Int) * (476958967758479697841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51751635003863652242940062617176180728747851177032772690875912337976916282675360961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02AtanP3 * (q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (51751635003863652242940062617176180728747851177032772690875912337976916282675360961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51751635003863652242940062617176180728747851177032772690875912337976916282675360961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51751635003863652242940062617176180728747851177032772690875912337976916282675360961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F02AtanP3 * (q11EdgeS001G015082F02AtanDown ^ 2)) = q11EdgeS001G015082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02AtanDown ^ 2) 3 q11EdgeS001G015082F02AtanP3 q11EdgeS001G015082F02AtanP4 q11EdgeS001G015082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1292a8f50b7bcb8e : q11EdgeS001G015082F02AtanP5 = N3.frac (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanP5_exact : (q11EdgeS001G015082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G015082F02AtanP5 = N3.frac (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1292a8f50b7bcb8e
  have hBridge2 : q11EdgeS001G015082F02AtanP4 = N3.frac (51751635003863652242940062617176180728747851177032772690875912337976916282675360961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17d318ebe2a7cec1
  have hBridge3 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge10 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51751635003863652242940062617176180728747851177032772690875912337976916282675360961 : Int) * (476958967758479697841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02AtanP4 * (q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F02AtanP4 * (q11EdgeS001G015082F02AtanDown ^ 2)) = q11EdgeS001G015082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02AtanDown ^ 2) 4 q11EdgeS001G015082F02AtanP4 q11EdgeS001G015082F02AtanP5 q11EdgeS001G015082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3864665b1e0def9 : q11EdgeS001G015082F02AtanP6 = N3.frac (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanP6_exact : (q11EdgeS001G015082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G015082F02AtanP6 = N3.frac (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3864665b1e0def9
  have hBridge2 : q11EdgeS001G015082F02AtanP5 = N3.frac (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1292a8f50b7bcb8e
  have hBridge3 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21839390279 : Int) * (21839390279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (476958967758479697841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F02AtanDown ^ 2) = (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanDown) := pow_two q11EdgeS001G015082F02AtanDown
  have hBridge10 : (q11EdgeS001G015082F02AtanDown ^ 2) = N3.frac (476958967758479697841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24683406411256413063148147129591548236738291516670362730819839103434023347764255491627248011794887385201 : Int) * (476958967758479697841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F02AtanP5 * (q11EdgeS001G015082F02AtanDown ^ 2)) = N3.frac (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F02AtanP5 * (q11EdgeS001G015082F02AtanDown ^ 2)) = q11EdgeS001G015082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F02AtanDown ^ 2) 5 q11EdgeS001G015082F02AtanP5 q11EdgeS001G015082F02AtanP6 q11EdgeS001G015082F02AtanP5_exact hBridge19
def q11EdgeS001G015082F02AtanSeries : QI := ⟨((438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Rat) / (6435 * 2 ^ 520)), ((438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G015082F02AtanShifted : QI := ⟨((438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Rat) / (6435 * 2 ^ 520)), ((438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G015082F02AtanPositive : QI := ⟨((653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651 : Rat) / (122737884521484375 * 2 ^ 520)), ((653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G015082F02AtanValue : QI := ⟨((852636153663 : Rat) / 549755813888), ((13322439901 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_d7a757977dfe1bf8 : q11EdgeS001G015082F02AtanSeries.lo = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14e79efab7bcbd68 : q11EdgeS001G015082F02AtanSeries.hi = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanSeries_exact : atser q11EdgeS001G015082F02AtanRatio = q11EdgeS001G015082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082F02AtanRatio q11EdgeS001G015082F02AtanDown q11EdgeS001G015082F02AtanUp q11EdgeS001G015082F02AtanH0 q11EdgeS001G015082F02AtanP6 q11EdgeS001G015082F02AtanSeries
    q11EdgeS001G015082F02AtanDown_exact q11EdgeS001G015082F02AtanUp_exact q11EdgeS001G015082F02AtanH0_exact q11EdgeS001G015082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F02AtanDown = N3.frac (21839390279) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082F02AtanUp = N3.frac (2729923785) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G015082F02AtanH0 = N3.frac (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be79e5f4c8227399
  have hBridge7 : q11EdgeS001G015082F02AtanP6 = N3.frac (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3864665b1e0def9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21839390279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21839390279 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (21839390279 : Int) * (1278045631035501563364039354553230192164824895094316511356226926349406192540303279272305088495386719935229179081865564376099 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (27911737330555153546821903618003249846813778779660010806262375441433270558787101753051401943608383467699139643277644951820225200541621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanH0) = N3.frac (27911737330555153546821903618003249846813778779660010806262375441433270558787101753051401943608383467699139643277644951820225200541621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21839390279 : Int) * (11772972042675898583220812384204091865996975947484595172565839860352197109984395433101781128948253280515354235362877055051041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (257114531183754792665982482494069657050277327150891882313984730533646491080085099463375033605138128188516887398025495193553852664230439 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanP6) = N3.frac (257114531183754792665982482494069657050277327150891882313984730533646491080085099463375033605138128188516887398025495193553852664230439) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (257114531183754792665982482494069657050277327150891882313984730533646491080085099463375033605138128188516887398025495193553852664230439 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (257114531183754792665982482494069657050277327150891882313984730533646491080085099463375033605138128188516887398025495193553852664230439 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanP6) / (13 : Rat)) = N3.frac (257114531183754792665982482494069657050277327150891882313984730533646491080085099463375033605138128188516887398025495193553852664230439) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((27911737330555153546821903618003249846813778779660010806262375441433270558787101753051401943608383467699139643277644951820225200541621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (257114531183754792665982482494069657050277327150891882313984730533646491080085099463375033605138128188516887398025495193553852664230439 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanH0) - ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanP6) / (13 : Rat))) = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((27911737330555153546821903618003249846813778779660010806262375441433270558787101753051401943608383467699139643277644951820225200541621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (257114531183754792665982482494069657050277327150891882313984730533646491080085099463375033605138128188516887398025495193553852664230439 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (438661859079725200482769606605762933916721194696871403362666047869863305623038146768526587794060762318802470025654907235345488326280859132277839004962332834153 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanH0) + ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanP6) / (13 : Rat))) = N3.frac (438661859079725200482769606605762933916721194696871403362666047869863305623038146768526587794060762318802470025654907235345488326280859132277839004962332834153) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2729923785 : Int) * 1099511627776 - (21839390279 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082F02AtanUp - q11EdgeS001G015082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((438661859079725200482769606605762933916721194696871403362666047869863305623038146768526587794060762318802470025654907235345488326280859132277839004962332834153 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanH0) + ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F02AtanUp - q11EdgeS001G015082F02AtanDown)) = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082F02AtanSeries.lo = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a757977dfe1bf8
  have hBridge52 : q11EdgeS001G015082F02AtanSeries.hi = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e79efab7bcbd68
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanH0) - ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanP6) / (13 : Rat))) = q11EdgeS001G015082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanH0) + ((q11EdgeS001G015082F02AtanDown * q11EdgeS001G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F02AtanUp - q11EdgeS001G015082F02AtanDown)) = q11EdgeS001G015082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_77089959c62ffd7c : q11EdgeS001G015082F02AtanShifted.lo = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1f8f9506add19c4 : q11EdgeS001G015082F02AtanShifted.hi = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanShifted_exact : atanS q11EdgeS001G015082F02AtanReduced = q11EdgeS001G015082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082F02AtanReduced q11EdgeS001G015082F02AtanRatio q11EdgeS001G015082F02AtanIndex q11EdgeS001G015082F02AtanSeries q11EdgeS001G015082F02AtanShifted
    q11EdgeS001G015082F02AtanIndex_exact q11EdgeS001G015082F02AtanRatio_exact q11EdgeS001G015082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F02AtanSeries.lo = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a757977dfe1bf8
  have hBridge5 : q11EdgeS001G015082F02AtanSeries.hi = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e79efab7bcbd68
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082F02AtanSeries.lo) = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082F02AtanSeries.hi) = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082F02AtanShifted.lo = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77089959c62ffd7c
  have hBridge17 : q11EdgeS001G015082F02AtanShifted.hi = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f8f9506add19c4
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082F02AtanSeries.lo) = q11EdgeS001G015082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082F02AtanSeries.hi) = q11EdgeS001G015082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d37edb34bf1dcd5d : q11EdgeS001G015082F02AtanPositive.lo = N3.frac (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_508184aeecadd3fe : q11EdgeS001G015082F02AtanPositive.hi = N3.frac (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F02AtanPositive_exact : atanP q11EdgeS001G015082F02AtanMagnitude = q11EdgeS001G015082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082F02AtanMagnitude q11EdgeS001G015082F02AtanReduced q11EdgeS001G015082F02AtanShifted q11EdgeS001G015082F02AtanPositive
    q11EdgeS001G015082F02AtanReduced_exact q11EdgeS001G015082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F02AtanMagnitude = N3.frac (24553315306310477627941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (24553315306310477627941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24065617475660477627940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082F02AtanShifted.lo = N3.frac (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77089959c62ffd7c
  have hBridge24 : q11EdgeS001G015082F02AtanShifted.hi = N3.frac (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f8f9506add19c4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (438661859099813652404053016614703512090440219874363632410715137225641980658227413907831779559534932092016040860068393537111739944613066855774059120908310116713 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F02AtanShifted.hi) = N3.frac (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (438661859079725200482515063219891016671981872039202274402186273315983922659547301885298277767891478070333728742385820488438856607756813892036220690824744699543 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F02AtanShifted.lo) = N3.frac (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082F02AtanPositive.lo = N3.frac (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d37edb34bf1dcd5d
  have hBridge46 : q11EdgeS001G015082F02AtanPositive.hi = N3.frac (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508184aeecadd3fe
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F02AtanShifted.hi) = q11EdgeS001G015082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F02AtanShifted.lo) = q11EdgeS001G015082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082F02AtanValue_exact : atanI q11EdgeS001G015082F02AtanArgument = q11EdgeS001G015082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082F02AtanArgument q11EdgeS001G015082F02AtanMagnitude q11EdgeS001G015082F02AtanPositive q11EdgeS001G015082F02AtanValue
    q11EdgeS001G015082F02AtanMagnitude_exact q11EdgeS001G015082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F02AtanArgument = N3.frac (24553315306310477627941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (24553315306310477627941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24553315306310477627941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F02AtanPositive.lo = N3.frac (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d37edb34bf1dcd5d
  have hBridge10 : q11EdgeS001G015082F02AtanPositive.hi = N3.frac (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508184aeecadd3fe
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1705272307326 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67697653880298436262953955187504613712566454716464638619220029033847624100854275975823196122700715856959154014928169652391190752082349815432727810958746468587535535676850176 rfl
  have hInt13 : (653386702698089721466078034545416030717847791082911608005966149600304653129730729521349207865134174537878919625840239684195444702929766379071846101532318294756746106639718651 : Int) * 1099511627776 < ((1705272307326 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 353587717355935022407743558794207397177715376609277799787279570040124795496427339237653664759643149168359962232288811486495070165373100270530653689793944731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G015082F02AtanPositive.lo) = N3.frac (1705272307326) 1099511627776 := root129_rdn_cert (1705272307326 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1705272307328 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67697656201677419401472082994765437371071207039865516773219269160624116166948430785514819765390038260145485370194819664189132798141868488103905607596637283696921888300204031 rfl
  have hInt17 : (653386702698472878281263111940896447572863158151018893913546542519858667026144790932676206151468274226603513557740716582424474124666802154588547578812534643872209071272388357 : Int) * 1099511627776 ≤ (1705272307328 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 353587715034556039269225430986946573519210624285876921633280329913348303430333184427962041116953826765173630877022161474697128119313581597859475893156053916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G015082F02AtanPositive.hi) = N3.frac (1705272307328) 1099511627776 := root129_rup_cert (1705272307328 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082F02AtanValue.lo = N3.frac (852636153663) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G015082F02AtanValue.hi = N3.frac (13322439901) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705272307326 : Int) * 549755813888 = (852636153663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082F02AtanPositive.lo) = q11EdgeS001G015082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705272307328 : Int) * 8589934592 = (13322439901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082F02AtanPositive.hi) = q11EdgeS001G015082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082F02 : EV := ⟨⟨((1672377231707 : Rat) / 549755813888), ((3344754463525 : Rat) / 1099511627776)⟩, ⟨((3495993148723 : Rat) / 2199023255552), ((109249785899 : Rat) / 68719476736)⟩, ⟨((852636153663 : Rat) / 549755813888), ((13322439901 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS001G015082F02AtU_exact : edge q11EdgeS001G015082F02U q11EdgeS001G015082Y = q11EdgeS001G015082F02 := by
  refine q11Edge082_exact q11EdgeS001G015082F02U q11EdgeS001G015082Y q11EdgeS001G015082F02LogArgument q11EdgeS001G015082F02AtanArgument q11EdgeS001G015082F02LogValue q11EdgeS001G015082F02AtanValue q11EdgeS001G015082F02
    q11EdgeS001G015082F02LogArgument_exact q11EdgeS001G015082F02AtanArgument_exact q11EdgeS001G015082F02LogValue_exact q11EdgeS001G015082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F02U = N3.frac (24553315306310477627941) (5009071115120639045000) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (5009071115120639045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009071115120639044999 rfl
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (24553315306310477627941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24553315306310477627941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082F02LogValue.lo = N3.frac (3495993148723) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082F02LogValue.hi = N3.frac (109249785899) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495993148723 : Int) * (2199023255552 : Int) = (3495993148723 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.lo) = N3.frac (3495993148723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (109249785899 : Int) * (68719476736 : Int) = (109249785899 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.hi) = N3.frac (109249785899) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082F02AtanValue.lo = N3.frac (852636153663) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G015082F02AtanValue.hi = N3.frac (13322439901) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495993148723 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296969893171 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296969893171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24553315306310477627941 : Int) * (1296969893171 : Int) * (11015063870864074645962584227840000 : Int) = (31844910729819379311268624254690911 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.lo) - (1 : Rat))) = N3.frac (31844910729819379311268624254690911) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (852636153663 : Int) * (4302759324556279158579134464 : Int) = (649732503867508048704609375 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.lo) = N3.frac (649732503867508048704609375) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31844910729819379311268624254690911 : Int) * 4302759324556279158579134464 + (649732503867508048704609375 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (33508225939720199915952424254690911 : Int) * 11015063870864074645962584227840000 * 4302759324556279158579134464 := rfl
  have hBridge57 : ((q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.lo)) = N3.frac (33508225939720199915952424254690911) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((109249785899 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (40530309163 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.hi) - (1 : Rat)) = N3.frac (40530309163) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24553315306310477627941 : Int) * (40530309163 : Int) * (344220745964502332686330757120000 : Int) = (995153460341383703126643617123383 : Int) * 5009071115120639045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.hi) - (1 : Rat))) = N3.frac (995153460341383703126643617123383) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67230614446191861852798976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (13322439901 : Int) * (67230614446191861852798976 : Int) = (10152070372941719946328125 : Int) * 1001814223024127809 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.hi) = N3.frac (10152070372941719946328125) (67230614446191861852798976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67230614446191861852798976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((995153460341383703126643617123383 : Int) * 67230614446191861852798976 + (10152070372941719946328125 : Int) * 344220745964502332686330757120000) * (344220745964502332686330757120000 : Int) = (1047132060650845309251843617123383 : Int) * 344220745964502332686330757120000 * 67230614446191861852798976 := rfl
  have hBridge77 : ((q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.hi)) = N3.frac (1047132060650845309251843617123383) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3344754463414 : Int) * 11015063870864074645962584227840000 ≤ (33508225939720199915952424254690911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4838482590762951138788437116583936 rfl
  have hInt80 : (33508225939720199915952424254690911 : Int) * 1099511627776 < ((3344754463414 : Int)+1) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6176581280101123507174147111256063 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.lo))) = N3.frac (3344754463414) 1099511627776 := root129_rdn_cert (3344754463414 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344220745964502332686330757120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3344754463525 : Int)-1) * 344220745964502332686330757120000 < (1047132060650845309251843617123383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317996253953886893400205671006207 rfl
  have hInt84 : (1047132060650845309251843617123383 : Int) * 1099511627776 ≤ (3344754463525 : Int) * 344220745964502332686330757120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26224492010615439286125086113792 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.hi))) = N3.frac (3344754463525) 1099511627776 := root129_rup_cert (3344754463525 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082F02.g.lo = N3.frac (1672377231707) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3344754463414 : Int) * 549755813888 = (1672377231707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.lo))) = q11EdgeS001G015082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082F02.g.hi = N3.frac (3344754463525) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3344754463525 : Int) * 1099511627776 = (3344754463525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F02AtanValue.hi))) = q11EdgeS001G015082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082F02.l.lo = N3.frac (3495993148723) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495993148723 : Int) * 2199023255552 = (3495993148723 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.lo) = q11EdgeS001G015082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082F02.l.hi = N3.frac (109249785899) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (109249785899 : Int) * 68719476736 = (109249785899 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F02LogValue.hi) = q11EdgeS001G015082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082F02.a.lo = N3.frac (852636153663) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852636153663 : Int) * 549755813888 = (852636153663 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G015082F02AtanValue.lo = q11EdgeS001G015082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082F02.a.hi = N3.frac (13322439901) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (13322439901 : Int) * 8589934592 = (13322439901 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS001G015082F02AtanValue.hi = q11EdgeS001G015082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082F02_exact : edge (q11EdgeS001G015082X + frequencyEdge 2) q11EdgeS001G015082Y = q11EdgeS001G015082F02 := by
  rw [q11EdgeS001G015082F02U_exact]
  exact q11EdgeS001G015082F02AtU_exact

end Li2Lean.P0.Q11Data
end
