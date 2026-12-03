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
def q11EdgeS001G015082F01U : Rat := ((19544244191189838582941 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082F01LogArgument : Rat := ((382215330178878463804203160579035046936209481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082F01AtanArgument : Rat := ((19544244191189838582941 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082F01U_exact : q11EdgeS001G015082X + frequencyEdge 1 = q11EdgeS001G015082F01U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 2 + (3 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (19544244191189838582941 : Int) * 5009071115120639045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G015082X + frequencyEdge 1) = N3.frac (19544244191189838582941) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082F01U = N3.frac (19544244191189838582941) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19544244191189838582941 : Int) * 5009071115120639045000 = (19544244191189838582941 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X + frequencyEdge 1) = q11EdgeS001G015082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082F01LogArgument_exact : q11EdgeS001G015082F01U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082F01LogArgument := by
  have hBridge1 : q11EdgeS001G015082F01U = N3.frac (19544244191189838582941) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19544244191189838582941 : Int) * (19544244191189838582941 : Int) * (25090793436335922336315924129178512025000000 : Int) = (381977481004857747724780660579035046936209481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082F01U * q11EdgeS001G015082F01U) = N3.frac (381977481004857747724780660579035046936209481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01U ^ 2) = (q11EdgeS001G015082F01U * q11EdgeS001G015082F01U) := pow_two q11EdgeS001G015082F01U
  have hBridge8 : (q11EdgeS001G015082F01U ^ 2) = N3.frac (381977481004857747724780660579035046936209481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381977481004857747724780660579035046936209481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (382215330178878463804203160579035046936209481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082F01U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (382215330178878463804203160579035046936209481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082F01LogArgument = N3.frac (382215330178878463804203160579035046936209481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382215330178878463804203160579035046936209481 : Int) * 25090793436335922336315924129178512025000000 = (382215330178878463804203160579035046936209481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082F01U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082F01AtanArgument_exact : q11EdgeS001G015082F01U / q11EdgeS001G015082Y = q11EdgeS001G015082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G015082F01U = N3.frac (19544244191189838582941) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19544244191189838582941 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (19544244191189838582941 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082F01U / q11EdgeS001G015082Y) = N3.frac (19544244191189838582941) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082F01AtanArgument = N3.frac (19544244191189838582941) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19544244191189838582941 : Int) * 487697830650000000000 = (19544244191189838582941 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082F01U / q11EdgeS001G015082Y) = q11EdgeS001G015082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082F01LogK : Int := 4
def q11EdgeS001G015082F01LogDown : Rat := ((1046823710737 : Rat) / 1099511627776)
def q11EdgeS001G015082F01LogUp : Rat := ((523411855369 : Rat) / 549755813888)
def q11EdgeS001G015082F01LogY : Rat := ((-52687917039 : Rat) / 2146335338513)
theorem q11EdgeS001G015082F01LogK_exact : logRed q11EdgeS001G015082F01LogArgument = q11EdgeS001G015082F01LogK := by
  have hBridge1 : q11EdgeS001G015082F01LogArgument = N3.frac (382215330178878463804203160579035046936209481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2038002109941150166200078275958969562628921 : Int) * 382215330178878463804203160579035046936209481 + (-31045476952846841366012231693134737269297005 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082F01LogArgument.num = (382215330178878463804203160579035046936209481 : Int) ∧ q11EdgeS001G015082F01LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (2038002109941150166200078275958969562628921) (-31045476952846841366012231693134737269297005) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382215330178878463804203160579035046936209481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382215330178878463804203160579035046936209481 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382215330178878463804203160579035046936209481 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (382215330178878463804203160579035046936209481 : Int) * 1 * (401452694981374757381054786066856192400000000 : Int) = (382215330178878463804203160579035046936209481 : Int) * 25090793436335922336315924129178512025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082F01LogArgument / pow2z (4 : Int)) = N3.frac (382215330178878463804203160579035046936209481) (401452694981374757381054786066856192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (401452694981374757381054786066856192400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401452694981374757381054786066856192399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382215330178878463804203160579035046936209481 : Int) * 3 ≤ (4 : Int) * 401452694981374757381054786066856192400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459164789388863638111609662530319628791371557 rfl
  have hBridge42 : (q11EdgeS001G015082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (401452694981374757381054786066856192400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401452694981374757381054786066856192399999999 rfl
  have hInt45 : (2 : Int) * 401452694981374757381054786066856192400000000 ≤ (382215330178878463804203160579035046936209481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343740600573885876650499909603392756008628443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G015082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382215330178878463804203160579035046936209481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G015082F01LogDown_exact : rdn (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK) = q11EdgeS001G015082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogArgument = N3.frac (382215330178878463804203160579035046936209481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401452694981374757381054786066856192400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382215330178878463804203160579035046936209481 : Int) * 1 * (401452694981374757381054786066856192400000000 : Int) = (382215330178878463804203160579035046936209481 : Int) * 25090793436335922336315924129178512025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK) = N3.frac (382215330178878463804203160579035046936209481) (401452694981374757381054786066856192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401452694981374757381054786066856192400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046823710737 : Int) * 401452694981374757381054786066856192400000000 ≤ (382215330178878463804203160579035046936209481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148216368170863385258654460269430290834144256 rfl
  have hInt18 : (382215330178878463804203160579035046936209481 : Int) * 1099511627776 < ((1046823710737 : Int)+1) * 401452694981374757381054786066856192400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253236326810511372122400325797425901565855743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK)) = N3.frac (1046823710737) 1099511627776 := root129_rdn_cert (1046823710737 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F01LogDown = N3.frac (1046823710737) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046823710737 : Int) * 1099511627776 = (1046823710737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK)) = q11EdgeS001G015082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F01LogUp_exact : rup (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK) = q11EdgeS001G015082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogArgument = N3.frac (382215330178878463804203160579035046936209481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401452694981374757381054786066856192400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382215330178878463804203160579035046936209481 : Int) * 1 * (401452694981374757381054786066856192400000000 : Int) = (382215330178878463804203160579035046936209481 : Int) * 25090793436335922336315924129178512025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK) = N3.frac (382215330178878463804203160579035046936209481) (401452694981374757381054786066856192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401452694981374757381054786066856192400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046823710738 : Int)-1) * 401452694981374757381054786066856192400000000 < (382215330178878463804203160579035046936209481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148216368170863385258654460269430290834144255 rfl
  have hInt18 : (382215330178878463804203160579035046936209481 : Int) * 1099511627776 ≤ (1046823710738 : Int) * 401452694981374757381054786066856192400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253236326810511372122400325797425901565855744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK)) = N3.frac (1046823710738) 1099511627776 := root129_rup_cert (1046823710738 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F01LogUp = N3.frac (523411855369) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046823710738 : Int) * 549755813888 = (523411855369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082F01LogArgument / pow2z q11EdgeS001G015082F01LogK)) = q11EdgeS001G015082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F01LogY_exact : logCoordinate q11EdgeS001G015082F01LogDown = q11EdgeS001G015082F01LogY := by
  have hBridge1 : q11EdgeS001G015082F01LogDown = N3.frac (1046823710737) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046823710737 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-52687917039 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082F01LogDown - (1 : Rat)) = N3.frac (-52687917039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046823710737 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2146335338513 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082F01LogDown + (1 : Rat)) = N3.frac (2146335338513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52687917039 : Int) * 1099511627776 * (2146335338513 : Int) = (-52687917039 : Int) * 1099511627776 * (2146335338513 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082F01LogDown - (1 : Rat)) / (q11EdgeS001G015082F01LogDown + (1 : Rat))) = N3.frac (-52687917039) (2146335338513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082F01LogDown = ((q11EdgeS001G015082F01LogDown - (1 : Rat)) / (q11EdgeS001G015082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082F01LogDown = N3.frac (-52687917039) (2146335338513) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt23 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52687917039 : Int) * 2146335338513 = (-52687917039 : Int) * 2146335338513 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082F01LogDown = q11EdgeS001G015082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082F01LogH0 : Rat := ((798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948 : Rat) / 798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865)
def q11EdgeS001G015082F01LogH1 : Rat := ((173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369 : Rat) / 520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755)
def q11EdgeS001G015082F01LogH2 : Rat := ((7531182312644797082379650159983376763396534216593858941722599141781393385568 : Rat) / 37639702845542611476712154799388451384284699262408601548681498391155894026465)
def q11EdgeS001G015082F01LogH3 : Rat := ((233553613047274094208399809072163053709461475614455 : Rat) / 1634109028894541792229580635611137500061653432525197)
def q11EdgeS001G015082F01LogH4 : Rat := ((50699293388264034230310548 : Rat) / 456068783149621715804065731)
def q11EdgeS001G015082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F01LogP1 : Rat := ((2776016601908546527521 : Rat) / 4606755385349714301051169)
def q11EdgeS001G015082F01LogP2 : Rat := ((7706268174071873688183855544912467210405441 : Rat) / 21222195180448594704280267994949837663138356266561)
def q11EdgeS001G015082F01LogP3 : Rat := ((21392728389982982315272078539336479152297367498640678099074641761 : Rat) / 97765461936474315523927674803606367231908309772489874152419476340664659809)
def q11EdgeS001G015082F01LogP4 : Rat := ((59386569170713050107603657519797897454910043402046350287407922041294895336343602404481 : Rat) / 450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721)
def q11EdgeS001G015082F01LogP5 : Rat := ((164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601 : Rat) / 2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849)
def q11EdgeS001G015082F01LogP6 : Rat := ((457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121 : Rat) / 9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481)
theorem q11EdgeS001G015082F01LogH6_exact : hsum (q11EdgeS001G015082F01LogY ^ 2) 6 0 = q11EdgeS001G015082F01LogH6 := by
  have hBridge1 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt2 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge6 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge8 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082F01LogH5_exact : hsum (q11EdgeS001G015082F01LogY ^ 2) 5 1 = q11EdgeS001G015082F01LogH5 := by
  have hBridge1 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt2 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge6 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge8 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2776016601908546527521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4606755385349714301051169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH6)) = q11EdgeS001G015082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 5 0 q11EdgeS001G015082F01LogH6 q11EdgeS001G015082F01LogH5 q11EdgeS001G015082F01LogH6_exact hBridge32
theorem q11EdgeS001G015082F01LogH4_exact : hsum (q11EdgeS001G015082F01LogY ^ 2) 4 2 = q11EdgeS001G015082F01LogH4 := by
  have hBridge1 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt2 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge6 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge8 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogH4 = N3.frac (50699293388264034230310548) (456068783149621715804065731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50674309238846857311562859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2776016601908546527521 : Int) * (1 : Int) * (50674309238846857311562859 : Int) = (2776016601908546527521 : Int) * 4606755385349714301051169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH5) = N3.frac (2776016601908546527521) (50674309238846857311562859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50674309238846857311562859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456068783149621715804065731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50674309238846857311562859 + (2776016601908546527521 : Int) * 9) * (456068783149621715804065731 : Int) = (50699293388264034230310548 : Int) * 9 * 50674309238846857311562859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH5)) = N3.frac (50699293388264034230310548) (456068783149621715804065731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456068783149621715804065731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456068783149621715804065731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50699293388264034230310548 : Int) * 456068783149621715804065731 = (50699293388264034230310548 : Int) * 456068783149621715804065731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH5)) = q11EdgeS001G015082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 4 1 q11EdgeS001G015082F01LogH5 q11EdgeS001G015082F01LogH4 q11EdgeS001G015082F01LogH5_exact hBridge32
theorem q11EdgeS001G015082F01LogH3_exact : hsum (q11EdgeS001G015082F01LogY ^ 2) 3 3 = q11EdgeS001G015082F01LogH3 := by
  have hBridge1 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt2 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge6 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge8 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogH3 = N3.frac (233553613047274094208399809072163053709461475614455) (1634109028894541792229580635611137500061653432525197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F01LogH4 = N3.frac (50699293388264034230310548) (456068783149621715804065731) := rfl
  have hInt19 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456068783149621715804065731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233444146984934541747082947944448214294521918932171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2776016601908546527521 : Int) * (50699293388264034230310548 : Int) * (233444146984934541747082947944448214294521918932171 : Int) = (15638008905650351616694446816405630705650954612 : Int) * 4606755385349714301051169 * 456068783149621715804065731 := rfl
  have hBridge23 : ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH4) = N3.frac (15638008905650351616694446816405630705650954612) (233444146984934541747082947944448214294521918932171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233444146984934541747082947944448214294521918932171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1634109028894541792229580635611137500061653432525197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233444146984934541747082947944448214294521918932171 + (15638008905650351616694446816405630705650954612 : Int) * 7) * (1634109028894541792229580635611137500061653432525197 : Int) = (233553613047274094208399809072163053709461475614455 : Int) * 7 * 233444146984934541747082947944448214294521918932171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH4)) = N3.frac (233553613047274094208399809072163053709461475614455) (1634109028894541792229580635611137500061653432525197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1634109028894541792229580635611137500061653432525197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1634109028894541792229580635611137500061653432525197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233553613047274094208399809072163053709461475614455 : Int) * 1634109028894541792229580635611137500061653432525197 = (233553613047274094208399809072163053709461475614455 : Int) * 1634109028894541792229580635611137500061653432525197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH4)) = q11EdgeS001G015082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 3 2 q11EdgeS001G015082F01LogH4 q11EdgeS001G015082F01LogH3 q11EdgeS001G015082F01LogH4_exact hBridge32
theorem q11EdgeS001G015082F01LogH2_exact : hsum (q11EdgeS001G015082F01LogY ^ 2) 2 4 = q11EdgeS001G015082F01LogH2 := by
  have hBridge1 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt2 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge6 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge8 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogH2 = N3.frac (7531182312644797082379650159983376763396534216593858941722599141781393385568) (37639702845542611476712154799388451384284699262408601548681498391155894026465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F01LogH3 = N3.frac (233553613047274094208399809072163053709461475614455) (1634109028894541792229580635611137500061653432525197) := rfl
  have hInt19 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1634109028894541792229580635611137500061653432525197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7527940569108522295342430959877690276856939852481720309736299678231178805293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2776016601908546527521 : Int) * (233553613047274094208399809072163053709461475614455 : Int) * (7527940569108522295342430959877690276856939852481720309736299678231178805293 : Int) = (648348707254957407443840021137297307918872822427726397259892710042916055 : Int) * 4606755385349714301051169 * 1634109028894541792229580635611137500061653432525197 := rfl
  have hBridge23 : ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH3) = N3.frac (648348707254957407443840021137297307918872822427726397259892710042916055) (7527940569108522295342430959877690276856939852481720309736299678231178805293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7527940569108522295342430959877690276856939852481720309736299678231178805293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37639702845542611476712154799388451384284699262408601548681498391155894026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7527940569108522295342430959877690276856939852481720309736299678231178805293 + (648348707254957407443840021137297307918872822427726397259892710042916055 : Int) * 5) * (37639702845542611476712154799388451384284699262408601548681498391155894026465 : Int) = (7531182312644797082379650159983376763396534216593858941722599141781393385568 : Int) * 5 * 7527940569108522295342430959877690276856939852481720309736299678231178805293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH3)) = N3.frac (7531182312644797082379650159983376763396534216593858941722599141781393385568) (37639702845542611476712154799388451384284699262408601548681498391155894026465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37639702845542611476712154799388451384284699262408601548681498391155894026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37639702845542611476712154799388451384284699262408601548681498391155894026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7531182312644797082379650159983376763396534216593858941722599141781393385568 : Int) * 37639702845542611476712154799388451384284699262408601548681498391155894026465 = (7531182312644797082379650159983376763396534216593858941722599141781393385568 : Int) * 37639702845542611476712154799388451384284699262408601548681498391155894026465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH3)) = q11EdgeS001G015082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 2 3 q11EdgeS001G015082F01LogH3 q11EdgeS001G015082F01LogH2 q11EdgeS001G015082F01LogH3_exact hBridge32
theorem q11EdgeS001G015082F01LogH1_exact : hsum (q11EdgeS001G015082F01LogY ^ 2) 1 5 = q11EdgeS001G015082F01LogH1 := by
  have hBridge1 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt2 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge6 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge8 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogH1 = N3.frac (173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369) (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F01LogH2 = N3.frac (7531182312644797082379650159983376763396534216593858941722599141781393385568) (37639702845542611476712154799388451384284699262408601548681498391155894026465) := rfl
  have hInt19 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37639702845542611476712154799388451384284699262408601548681498391155894026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173396903786666391039709152510232882001888054452463866911138735806869104595047162916697338917405187585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2776016601908546527521 : Int) * (7531182312644797082379650159983376763396534216593858941722599141781393385568 : Int) * (173396903786666391039709152510232882001888054452463866911138735806869104595047162916697338917405187585 : Int) = (20906687131901958455243277987389863107474117200596843276926837392328864107564501520914684276216928 : Int) * 4606755385349714301051169 * 37639702845542611476712154799388451384284699262408601548681498391155894026465 := rfl
  have hBridge23 : ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH2) = N3.frac (20906687131901958455243277987389863107474117200596843276926837392328864107564501520914684276216928) (173396903786666391039709152510232882001888054452463866911138735806869104595047162916697338917405187585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173396903786666391039709152510232882001888054452463866911138735806869104595047162916697338917405187585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173396903786666391039709152510232882001888054452463866911138735806869104595047162916697338917405187585 + (20906687131901958455243277987389863107474117200596843276926837392328864107564501520914684276216928 : Int) * 3) * (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 : Int) = (173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369 : Int) * 3 * 173396903786666391039709152510232882001888054452463866911138735806869104595047162916697338917405187585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH2)) = N3.frac (173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369) (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369 : Int) * 520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 = (173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369 : Int) * 520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH2)) = q11EdgeS001G015082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 1 4 q11EdgeS001G015082F01LogH2 q11EdgeS001G015082F01LogH1 q11EdgeS001G015082F01LogH2_exact hBridge32
theorem q11EdgeS001G015082F01LogH0_exact : hsum (q11EdgeS001G015082F01LogY ^ 2) 0 6 = q11EdgeS001G015082F01LogH0 := by
  have hBridge1 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt2 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge6 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge8 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F01LogH0 = N3.frac (798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948) (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F01LogH1 = N3.frac (173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369) (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755) := rfl
  have hInt19 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2776016601908546527521 : Int) * (173459623848062096915074882344195051591210476804065657440969516319046091187369856421260082970233838369 : Int) * (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) = (160508931854344007209124806134325436663585931909439137885159708599831710237194263685279214162883572235369688408175374751083 : Int) * 4606755385349714301051169 * 520190711359999173119127457530698646005664163357391600733416207420607313785141488750092016752215562755 := rfl
  have hBridge23 : ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH1) = N3.frac (160508931854344007209124806134325436663585931909439137885159708599831710237194263685279214162883572235369688408175374751083) (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 + (160508931854344007209124806134325436663585931909439137885159708599831710237194263685279214162883572235369688408175374751083 : Int) * 1) * (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) = (798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948 : Int) * 1 * 798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH1)) = N3.frac (798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948) (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948 : Int) * 798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 = (798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948 : Int) * 798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F01LogY ^ 2) * q11EdgeS001G015082F01LogH1)) = q11EdgeS001G015082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 0 5 q11EdgeS001G015082F01LogH1 q11EdgeS001G015082F01LogH0 q11EdgeS001G015082F01LogH1_exact hBridge32
theorem q11EdgeS001G015082F01LogP0_exact : (q11EdgeS001G015082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F01LogP0 := by
  have hBridge1 : q11EdgeS001G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082F01LogP1_exact : (q11EdgeS001G015082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F01LogP1 := by
  have hBridge1 : q11EdgeS001G015082F01LogP1 = N3.frac (2776016601908546527521) (4606755385349714301051169) := rfl
  have hBridge2 : q11EdgeS001G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt4 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge8 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge10 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2776016601908546527521 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 1 * 4606755385349714301051169 := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogP0 * (q11EdgeS001G015082F01LogY ^ 2)) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2776016601908546527521 : Int) * 4606755385349714301051169 = (2776016601908546527521 : Int) * 4606755385349714301051169 := rfl
  have hBridge19 : (q11EdgeS001G015082F01LogP0 * (q11EdgeS001G015082F01LogY ^ 2)) = q11EdgeS001G015082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 0 q11EdgeS001G015082F01LogP0 q11EdgeS001G015082F01LogP1 q11EdgeS001G015082F01LogP0_exact hBridge19
theorem q11EdgeS001G015082F01LogP2_exact : (q11EdgeS001G015082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F01LogP2 := by
  have hBridge1 : q11EdgeS001G015082F01LogP2 = N3.frac (7706268174071873688183855544912467210405441) (21222195180448594704280267994949837663138356266561) := rfl
  have hBridge2 : q11EdgeS001G015082F01LogP1 = N3.frac (2776016601908546527521) (4606755385349714301051169) := rfl
  have hBridge3 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt4 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge8 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge10 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge9.trans hBridge8
  have hInt11 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21222195180448594704280267994949837663138356266561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2776016601908546527521 : Int) * (2776016601908546527521 : Int) * (21222195180448594704280267994949837663138356266561 : Int) = (7706268174071873688183855544912467210405441 : Int) * 4606755385349714301051169 * 4606755385349714301051169 := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogP1 * (q11EdgeS001G015082F01LogY ^ 2)) = N3.frac (7706268174071873688183855544912467210405441) (21222195180448594704280267994949837663138356266561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21222195180448594704280267994949837663138356266561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21222195180448594704280267994949837663138356266561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7706268174071873688183855544912467210405441 : Int) * 21222195180448594704280267994949837663138356266561 = (7706268174071873688183855544912467210405441 : Int) * 21222195180448594704280267994949837663138356266561 := rfl
  have hBridge19 : (q11EdgeS001G015082F01LogP1 * (q11EdgeS001G015082F01LogY ^ 2)) = q11EdgeS001G015082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 1 q11EdgeS001G015082F01LogP1 q11EdgeS001G015082F01LogP2 q11EdgeS001G015082F01LogP1_exact hBridge19
theorem q11EdgeS001G015082F01LogP3_exact : (q11EdgeS001G015082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F01LogP3 := by
  have hBridge1 : q11EdgeS001G015082F01LogP3 = N3.frac (21392728389982982315272078539336479152297367498640678099074641761) (97765461936474315523927674803606367231908309772489874152419476340664659809) := rfl
  have hBridge2 : q11EdgeS001G015082F01LogP2 = N3.frac (7706268174071873688183855544912467210405441) (21222195180448594704280267994949837663138356266561) := rfl
  have hBridge3 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt4 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge8 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge10 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge9.trans hBridge8
  have hInt11 : (21222195180448594704280267994949837663138356266561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97765461936474315523927674803606367231908309772489874152419476340664659809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7706268174071873688183855544912467210405441 : Int) * (2776016601908546527521 : Int) * (97765461936474315523927674803606367231908309772489874152419476340664659809 : Int) = (21392728389982982315272078539336479152297367498640678099074641761 : Int) * 21222195180448594704280267994949837663138356266561 * 4606755385349714301051169 := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogP2 * (q11EdgeS001G015082F01LogY ^ 2)) = N3.frac (21392728389982982315272078539336479152297367498640678099074641761) (97765461936474315523927674803606367231908309772489874152419476340664659809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97765461936474315523927674803606367231908309772489874152419476340664659809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97765461936474315523927674803606367231908309772489874152419476340664659809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21392728389982982315272078539336479152297367498640678099074641761 : Int) * 97765461936474315523927674803606367231908309772489874152419476340664659809 = (21392728389982982315272078539336479152297367498640678099074641761 : Int) * 97765461936474315523927674803606367231908309772489874152419476340664659809 := rfl
  have hBridge19 : (q11EdgeS001G015082F01LogP2 * (q11EdgeS001G015082F01LogY ^ 2)) = q11EdgeS001G015082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 2 q11EdgeS001G015082F01LogP2 q11EdgeS001G015082F01LogP3 q11EdgeS001G015082F01LogP2_exact hBridge19
theorem q11EdgeS001G015082F01LogP4_exact : (q11EdgeS001G015082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F01LogP4 := by
  have hBridge1 : q11EdgeS001G015082F01LogP4 = N3.frac (59386569170713050107603657519797897454910043402046350287407922041294895336343602404481) (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721) := rfl
  have hBridge2 : q11EdgeS001G015082F01LogP3 = N3.frac (21392728389982982315272078539336479152297367498640678099074641761) (97765461936474315523927674803606367231908309772489874152419476340664659809) := rfl
  have hBridge3 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt4 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge8 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge10 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge9.trans hBridge8
  have hInt11 : (97765461936474315523927674803606367231908309772489874152419476340664659809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21392728389982982315272078539336479152297367498640678099074641761 : Int) * (2776016601908546527521 : Int) * (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 : Int) = (59386569170713050107603657519797897454910043402046350287407922041294895336343602404481 : Int) * 97765461936474315523927674803606367231908309772489874152419476340664659809 * 4606755385349714301051169 := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogP3 * (q11EdgeS001G015082F01LogY ^ 2)) = N3.frac (59386569170713050107603657519797897454910043402046350287407922041294895336343602404481) (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59386569170713050107603657519797897454910043402046350287407922041294895336343602404481 : Int) * 450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 = (59386569170713050107603657519797897454910043402046350287407922041294895336343602404481 : Int) * 450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 := rfl
  have hBridge19 : (q11EdgeS001G015082F01LogP3 * (q11EdgeS001G015082F01LogY ^ 2)) = q11EdgeS001G015082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 3 q11EdgeS001G015082F01LogP3 q11EdgeS001G015082F01LogP4 q11EdgeS001G015082F01LogP3_exact hBridge19
theorem q11EdgeS001G015082F01LogP5_exact : (q11EdgeS001G015082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F01LogP5 := by
  have hBridge1 : q11EdgeS001G015082F01LogP5 = N3.frac (164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601) (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849) := rfl
  have hBridge2 : q11EdgeS001G015082F01LogP4 = N3.frac (59386569170713050107603657519797897454910043402046350287407922041294895336343602404481) (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721) := rfl
  have hBridge3 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt4 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge8 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge10 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge9.trans hBridge8
  have hInt11 : (450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59386569170713050107603657519797897454910043402046350287407922041294895336343602404481 : Int) * (2776016601908546527521 : Int) * (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 : Int) = (164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601 : Int) * 450381568277055561142101694831773719485423518058347706262698015082776895052070553030382698486766721 * 4606755385349714301051169 := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogP4 * (q11EdgeS001G015082F01LogY ^ 2)) = N3.frac (164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601) (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601 : Int) * 2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 = (164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601 : Int) * 2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 := rfl
  have hBridge19 : (q11EdgeS001G015082F01LogP4 * (q11EdgeS001G015082F01LogY ^ 2)) = q11EdgeS001G015082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 4 q11EdgeS001G015082F01LogP4 q11EdgeS001G015082F01LogP5 q11EdgeS001G015082F01LogP4_exact hBridge19
theorem q11EdgeS001G015082F01LogP6_exact : (q11EdgeS001G015082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F01LogP6 := by
  have hBridge1 : q11EdgeS001G015082F01LogP6 = N3.frac (457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121) (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481) := rfl
  have hBridge2 : q11EdgeS001G015082F01LogP5 = N3.frac (164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601) (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849) := rfl
  have hBridge3 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hInt4 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge8 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge10 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge9.trans hBridge8
  have hInt11 : (2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164858101948289691307489603930059227937897248488086549373662121704664504892892074039160890102576078640221601 : Int) * (2776016601908546527521 : Int) * (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 : Int) = (457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121 : Int) * 2074797715122575753591913567254041763228043481343800034787167886917534034535222649298499387863367058497347618883446387346849 * 4606755385349714301051169 := rfl
  have hBridge15 : (q11EdgeS001G015082F01LogP5 * (q11EdgeS001G015082F01LogY ^ 2)) = N3.frac (457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121) (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121 : Int) * 9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 = (457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121 : Int) * 9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 := rfl
  have hBridge19 : (q11EdgeS001G015082F01LogP5 * (q11EdgeS001G015082F01LogY ^ 2)) = q11EdgeS001G015082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01LogY ^ 2) 5 q11EdgeS001G015082F01LogP5 q11EdgeS001G015082F01LogP6 q11EdgeS001G015082F01LogP5_exact hBridge19
def q11EdgeS001G015082F01LogPositive : QI := ⟨((2994501400133 : Rat) / 1099511627776), ((2994501400135 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082F01LogPositive_exact : logPos q11EdgeS001G015082F01LogArgument q11EdgeS001G015082F01LogK = q11EdgeS001G015082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082F01LogArgument q11EdgeS001G015082F01LogK q11EdgeS001G015082F01LogDown q11EdgeS001G015082F01LogUp q11EdgeS001G015082F01LogY q11EdgeS001G015082F01LogH0 q11EdgeS001G015082F01LogP6 q11EdgeS001G015082F01LogPositive
    q11EdgeS001G015082F01LogDown_exact q11EdgeS001G015082F01LogUp_exact q11EdgeS001G015082F01LogY_exact q11EdgeS001G015082F01LogH0_exact q11EdgeS001G015082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F01LogDown = N3.frac (1046823710737) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082F01LogUp = N3.frac (523411855369) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082F01LogY = N3.frac (-52687917039) (2146335338513) := rfl
  have hBridge7 : q11EdgeS001G015082F01LogH0 = N3.frac (798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948) (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865) := rfl
  have hBridge8 : q11EdgeS001G015082F01LogP6 = N3.frac (457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121) (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046823710737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046823710736 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2146335338513 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146335338512 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52687917039 : Int) * 1 < (0 : Int) * 2146335338513 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52687917038 rfl
  have hBridge16 : q11EdgeS001G015082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082F01LogY) = N3.frac (52687917039) (2146335338513) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52687917039) (2146335338513))
  have hInt18 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52687917039 : Int) * (798957629254046009140095848198940404279460326249272452530944796171850435006297914243607543541559201093714202958535034503287948 : Int) * (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 : Int) = (-42095413287813295584662405778414109588381326241113541013058485000991220506727885948185930690192251435932731989855302254884237976952545972 : Int) * 2146335338513 * 798797120322191665132886723392806078842796740317363013393059636463250603296060719979922264327396317521478833270126859128536865 := rfl
  have hBridge22 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0) = N3.frac (-42095413287813295584662405778414109588381326241113541013058485000991220506727885948185930690192251435932731989855302254884237976952545972) (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-42095413287813295584662405778414109588381326241113541013058485000991220506727885948185930690192251435932731989855302254884237976952545972 : Int) * (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 : Int) = (-84190826575626591169324811556828219176762652482227082026116970001982441013455771896371861380384502871865463979710604509768475953905091944 : Int) * 1 * 1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) = N3.frac (-84190826575626591169324811556828219176762652482227082026116970001982441013455771896371861380384502871865463979710604509768475953905091944) (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20514856779456315323760873391681562613516093185449623208209303015303679773381879199149286720918480161806631560871180781279924926813515437181850017785830962732753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52687917039 : Int) * (457648827967583882685578139887139957579308704929989186338443703788178922888016345462773562937991046442063664440092556070485181121 : Int) * (20514856779456315323760873391681562613516093185449623208209303015303679773381879199149286720918480161806631560871180781279924926813515437181850017785830962732753 : Int) = (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719 : Int) * 2146335338513 * 9558085547652208220696634951674167926925892620669622639277342318702671969838949964966707075150695502481786361054650994176982127664490610781699916481 := rfl
  have hBridge32 : ((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) = N3.frac (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719) (20514856779456315323760873391681562613516093185449623208209303015303679773381879199149286720918480161806631560871180781279924926813515437181850017785830962732753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2146335338513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52687917039 : Int) * (-52687917039 : Int) * (4606755385349714301051169 : Int) = (2776016601908546527521 : Int) * 2146335338513 * 2146335338513 := rfl
  have hBridge37 : (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) = N3.frac (2776016601908546527521) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082F01LogY ^ 2) = (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogY) := pow_two q11EdgeS001G015082F01LogY
  have hBridge39 : (q11EdgeS001G015082F01LogY ^ 2) = N3.frac (2776016601908546527521) (4606755385349714301051169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4606755385349714301051169 - (2776016601908546527521 : Int) * 1) * (4606755385349714301051169 : Int) = (4603979368747805754523648 : Int) * 1 * 4606755385349714301051169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2)) = N3.frac (4603979368747805754523648) (4606755385349714301051169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20514856779456315323760873391681562613516093185449623208209303015303679773381879199149286720918480161806631560871180781279924926813515437181850017785830962732753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4606755385349714301051169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20502494589966798160147501297618716774865189212633771409963729858487592213222075170824129452525967596781842001837570951910503345699879724547536413977518828158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4603979368747805754523648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719 : Int) * 4606755385349714301051169 * (20502494589966798160147501297618716774865189212633771409963729858487592213222075170824129452525967596781842001837570951910503345699879724547536413977518828158976 : Int) = (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719 : Int) * 20514856779456315323760873391681562613516093185449623208209303015303679773381879199149286720918480161806631560871180781279924926813515437181850017785830962732753 * (4603979368747805754523648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))) = N3.frac (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719) (20502494589966798160147501297618716774865189212633771409963729858487592213222075170824129452525967596781842001837570951910503345699879724547536413977518828158976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20502494589966798160147501297618716774865189212633771409963729858487592213222075170824129452525967596781842001837570951910503345699879724547536413977518828158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719 : Int) * (10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 : Int) = (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719 : Int) * 1 * 20502494589966798160147501297618716774865189212633771409963729858487592213222075170824129452525967596781842001837570951910503345699879724547536413977518828158976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2)))) = N3.frac (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719) (10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G015082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G015082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G015082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523411855369 : Int) * 1099511627776 - (1046823710737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G015082F01LogUp - q11EdgeS001G015082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046823710737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046823710737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046823710737 : Int) = (1 : Int) * 1099511627776 * (1046823710737 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082F01LogUp - q11EdgeS001G015082F01LogDown) / q11EdgeS001G015082F01LogDown) = N3.frac (1) (1046823710737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-84190826575626591169324811556828219176762652482227082026116970001982441013455771896371861380384502871865463979710604509768475953905091944 : Int) * 10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 - (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719 : Int) * 1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745) * (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) = (-27686630613714950144690367126068445785414021316529314056583587880141668531667997164845719130882006437688778213827769355418515951519667382226997763546927490588953 : Int) * 1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 * 10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) = N3.frac (-27686630613714950144690367126068445785414021316529314056583587880141668531667997164845719130882006437688778213827769355418515951519667382226997763546927490588953) (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27686630613714950144690367126068445785414021316529314056583587880141668531667997164845719130882006437688778213827769355418515951519667382226997763546927490588953 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840) * (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 : Int) = (146441503956718162779057771697748012927379457042695924376647569767777178407866518484435395882892374140306868310422639814681280438900218819123344263549270330024978437456237560887 : Int) * 563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) + ((q11EdgeS001G015082F01LogK : Rat) * L2.lo)) = N3.frac (146441503956718162779057771697748012927379457042695924376647569767777178407866518484435395882892374140306868310422639814681280438900218819123344263549270330024978437456237560887) (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-84190826575626591169324811556828219176762652482227082026116970001982441013455771896371861380384502871865463979710604509768475953905091944 : Int) * 10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 + (24112563480951642592211249556125566907920596308321800552967034041563461118012183497018577546919317356264246471975930979723179059382137020719 : Int) * 1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745) * (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) = (-27686630613714950142037985143163765100270783865355501696712322286226270470841623420273738407900666253016734683666644446229448839602314974457448067014892418309863 : Int) * 1714486487649940839209061564582181831102018308940720298402498407553147701709801958977508955768567639427372904755202018958101636318174781745 * 10251247294983399080073750648809358387432594606316885704981864929243796106611037585412064726262983798390921000918785475955251672849939862273768206988759414079488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) = N3.frac (-27686630613714950142037985143163765100270783865355501696712322286226270470841623420273738407900666253016734683666644446229448839602314974457448067014892418309863) (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046823710737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27686630613714950142037985143163765100270783865355501696712322286226270470841623420273738407900666253016734683666644446229448839602314974457448067014892418309863 : Int) * 1046823710737 + (1 : Int) * 563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840) * (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) = (-27686630613176350762370572750881235167344168981229618138203074792058711763266192196633881936389250696293673029277287697932663244554216705402863634520687138381543 : Int) * 563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 * 1046823710737 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) + ((q11EdgeS001G015082F01LogUp - q11EdgeS001G015082F01LogDown) / q11EdgeS001G015082F01LogDown)) = N3.frac (-27686630613176350762370572750881235167344168981229618138203074792058711763266192196633881936389250696293673029277287697932663244554216705402863634520687138381543) (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27686630613176350762370572750881235167344168981229618138203074792058711763266192196633881936389250696293673029277287697932663244554216705402863634520687138381543 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840) * (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 : Int) = (146441503956769527619047917264696289296062897964292237353829546458209981716687034617996098429769966609539976776030124450333045816628450581202038559151422879950557413661827529673 : Int) * 563818601224086949404056285684514711308792703347428713774002571108408785863607067197663559944464108911500655050533201177538842006746692425057251384381767774371840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) + ((q11EdgeS001G015082F01LogUp - q11EdgeS001G015082F01LogDown) / q11EdgeS001G015082F01LogDown)) + ((q11EdgeS001G015082F01LogK : Rat) * L2.hi)) = N3.frac (146441503956769527619047917264696289296062897964292237353829546458209981716687034617996098429769966609539976776030124450333045816628450581202038559151422879950557413661827529673) (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994501400133 : Int) * 53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 ≤ (146441503956718162779057771697748012927379457042695924376647569767777178407866518484435395882892374140306868310422639814681280438900218819123344263549270330024978437456237560887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12629704357748100491869571915559900841301463805106199394853304261589862470258592672645508846185303679846417969292361945830569379116193430627772752173245434808769335417280397312 rfl
  have hInt115 : (146441503956718162779057771697748012927379457042695924376647569767777178407866518484435395882892374140306868310422639814681280438900218819123344263549270330024978437456237560887 : Int) * 1099511627776 < ((2994501400133 : Int)+1) * 53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41140227552202818602602958991547901674566980956878503075354155293884303051707108163313311491535959148169925629124271772425316890142943954269197175078738949191230664582719602687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) + ((q11EdgeS001G015082F01LogK : Rat) * L2.lo))) = N3.frac (2994501400133) 1099511627776 := root129_rdn_cert (2994501400133 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994501400135 : Int)-1) * 53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 < (146441503956769527619047917264696289296062897964292237353829546458209981716687034617996098429769966609539976776030124450333045816628450581202038559151422879950557413661827529673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15336011275815913511886775937096536086524692944429433191706656734200209584090772060217330574918328264281218805258561381582284783186970411939271083063708837860567945729170997247 rfl
  have hInt119 : (146441503956769527619047917264696289296062897964292237353829546458209981716687034617996098429769966609539976776030124450333045816628450581202038559151422879950557413661827529673 : Int) * 1099511627776 ≤ (2994501400135 : Int) * 53769931909950919094472530907107802515868444761984702470207459555474165521965700835958820337721262828016343598416633718255886269259137384896969927251984384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38433920634135005582585754970011266429343751817555269278500802821273955937874928775741489762802934563735124793158072336673601486072166972957698844188275546139432054270829002752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) + ((q11EdgeS001G015082F01LogUp - q11EdgeS001G015082F01LogDown) / q11EdgeS001G015082F01LogDown)) + ((q11EdgeS001G015082F01LogK : Rat) * L2.hi))) = N3.frac (2994501400135) 1099511627776 := root129_rup_cert (2994501400135 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082F01LogPositive.lo = N3.frac (2994501400133) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G015082F01LogPositive.hi = N3.frac (2994501400135) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994501400133 : Int) * 1099511627776 = (2994501400133 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) + ((q11EdgeS001G015082F01LogK : Rat) * L2.lo))) = q11EdgeS001G015082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994501400135 : Int) * 1099511627776 = (2994501400135 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082F01LogY * q11EdgeS001G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F01LogY) * q11EdgeS001G015082F01LogP6) / ((1 : Rat) - (q11EdgeS001G015082F01LogY ^ 2))))) + ((q11EdgeS001G015082F01LogUp - q11EdgeS001G015082F01LogDown) / q11EdgeS001G015082F01LogDown)) + ((q11EdgeS001G015082F01LogK : Rat) * L2.hi))) = q11EdgeS001G015082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082F01LogValue : QI := ⟨((2994501400133 : Rat) / 1099511627776), ((2994501400135 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082F01LogValue_exact : logI q11EdgeS001G015082F01LogArgument = q11EdgeS001G015082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082F01LogArgument q11EdgeS001G015082F01LogK q11EdgeS001G015082F01LogPositive q11EdgeS001G015082F01LogValue q11EdgeS001G015082F01LogK_exact q11EdgeS001G015082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F01LogArgument = N3.frac (382215330178878463804203160579035046936209481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (382215330178878463804203160579035046936209481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382215330178878463804203160579035046936209480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F01LogPositive.lo = N3.frac (2994501400133) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082F01LogPositive.hi = N3.frac (2994501400135) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G015082F01LogValue.lo = N3.frac (2994501400133) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082F01LogValue.hi = N3.frac (2994501400135) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994501400133 : Int) * 1099511627776 = (2994501400133 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082F01LogPositive.lo = q11EdgeS001G015082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2994501400135 : Int) * 1099511627776 = (2994501400135 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G015082F01LogPositive.hi = q11EdgeS001G015082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082F01AtanMagnitude : Rat := ((19544244191189838582941 : Rat) / 487697830650000000000)
def q11EdgeS001G015082F01AtanReduced : Rat := ((487697830650000000000 : Rat) / 19544244191189838582941)
def q11EdgeS001G015082F01AtanRatio : Rat := ((487697830650000000000 : Rat) / 19544244191189838582941)
def q11EdgeS001G015082F01AtanDown : Rat := ((27436693401 : Rat) / 1099511627776)
def q11EdgeS001G015082F01AtanUp : Rat := ((13718346701 : Rat) / 549755813888)
def q11EdgeS001G015082F01AtanIndex : Nat := 0
theorem q11EdgeS001G015082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082F01AtanArgument = q11EdgeS001G015082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082F01AtanArgument = N3.frac (19544244191189838582941) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (19544244191189838582941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19544244191189838582941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082F01AtanMagnitude = N3.frac (19544244191189838582941) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19544244191189838582941 : Int) * 487697830650000000000 = (19544244191189838582941 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082F01AtanArgument = q11EdgeS001G015082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082F01AtanMagnitude = q11EdgeS001G015082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G015082F01AtanMagnitude = N3.frac (19544244191189838582941) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (19544244191189838582941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19056546360539838582940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (19544244191189838582941 : Int) = (487697830650000000000 : Int) * 1 * (19544244191189838582941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082F01AtanMagnitude) = N3.frac (487697830650000000000) (19544244191189838582941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082F01AtanReduced = N3.frac (487697830650000000000) (19544244191189838582941) := rfl
  have hInt14 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 19544244191189838582941 = (487697830650000000000 : Int) * 19544244191189838582941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082F01AtanMagnitude) = q11EdgeS001G015082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082F01AtanIndex_exact : atIdx q11EdgeS001G015082F01AtanReduced = q11EdgeS001G015082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G015082F01AtanReduced = N3.frac (487697830650000000000) (19544244191189838582941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19544244191189838582941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19544244191189838582940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (487697830650000000000 : Int) * 8 < (1 : Int) * 19544244191189838582941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15642661545989838582940 rfl
  have hBridge13 : q11EdgeS001G015082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082F01AtanIndex]
theorem q11EdgeS001G015082F01AtanRatio_exact : (q11EdgeS001G015082F01AtanReduced - (q11EdgeS001G015082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082F01AtanReduced * ((q11EdgeS001G015082F01AtanIndex : Rat) / 4)) = q11EdgeS001G015082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G015082F01AtanReduced = N3.frac (487697830650000000000) (19544244191189838582941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 1 - (0 : Int) * 19544244191189838582941) * (19544244191189838582941 : Int) = (487697830650000000000 : Int) * 19544244191189838582941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082F01AtanReduced - ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (487697830650000000000) (19544244191189838582941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19544244191189838582941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082F01AtanReduced * ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082F01AtanReduced * ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (487697830650000000000 : Int) * 1 * (19544244191189838582941 : Int) = (487697830650000000000 : Int) * 19544244191189838582941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F01AtanReduced - ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F01AtanReduced * ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (487697830650000000000) (19544244191189838582941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082F01AtanRatio = N3.frac (487697830650000000000) (19544244191189838582941) := rfl
  have hInt35 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19544244191189838582941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (487697830650000000000 : Int) * 19544244191189838582941 = (487697830650000000000 : Int) * 19544244191189838582941 := rfl
  have hBridge38 : ((q11EdgeS001G015082F01AtanReduced - ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F01AtanReduced * ((q11EdgeS001G015082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082F01AtanDown_exact : rdn q11EdgeS001G015082F01AtanRatio = q11EdgeS001G015082F01AtanDown := by
  have hBridge1 : q11EdgeS001G015082F01AtanRatio = N3.frac (487697830650000000000) (19544244191189838582941) := rfl
  have hInt2 : 0 < (19544244191189838582941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27436693401 : Int) * 19544244191189838582941 ≤ (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12854657547567474127659 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 < ((27436693401 : Int)+1) * 19544244191189838582941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6689586643622364455281 rfl
  have hBridge5 : (rdn q11EdgeS001G015082F01AtanRatio) = N3.frac (27436693401) 1099511627776 := root129_rdn_cert (27436693401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27436693401 : Int) * 1099511627776 = (27436693401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082F01AtanRatio) = q11EdgeS001G015082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082F01AtanUp_exact : rup q11EdgeS001G015082F01AtanRatio = q11EdgeS001G015082F01AtanUp := by
  have hBridge1 : q11EdgeS001G015082F01AtanRatio = N3.frac (487697830650000000000) (19544244191189838582941) := rfl
  have hInt2 : 0 < (19544244191189838582941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27436693402 : Int)-1) * 19544244191189838582941 < (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12854657547567474127658 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 ≤ (27436693402 : Int) * 19544244191189838582941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6689586643622364455282 rfl
  have hBridge5 : (rup q11EdgeS001G015082F01AtanRatio) = N3.frac (27436693402) 1099511627776 := root129_rup_cert (27436693402 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F01AtanUp = N3.frac (13718346701) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27436693402 : Int) * 549755813888 = (13718346701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082F01AtanRatio) = q11EdgeS001G015082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082F01AtanH0 : Rat := ((993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G015082F01AtanH1 : Rat := ((822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G015082F01AtanH2 : Rat := ((135986743503506096716865732401089970480491404802500380439544167165029533677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G015082F01AtanH3 : Rat := ((16068736030909844843141932677151503716127882795815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G015082F01AtanH4 : Rat := ((13291409066457896629246727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G015082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F01AtanP1 : Rat := ((752772144780476946801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082F01AtanP2 : Rat := ((566665901957399345781069687175810984133601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082F01AtanP3 : Rat := ((426570306390434975203759033994228669495789948608215962753560401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082F01AtanP4 : Rat := ((321110244441192927704294313356558392872549958410551209510386900647799302564617227201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082F01AtanP5 : Rat := ((241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082F01AtanP6 : Rat := ((181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082F01AtanH6_exact : hsum (-q11EdgeS001G015082F01AtanDown ^ 2) 6 0 = q11EdgeS001G015082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge8 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (-752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082F01AtanH5_exact : hsum (-q11EdgeS001G015082F01AtanDown ^ 2) 5 1 = q11EdgeS001G015082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge8 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (-752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-752772144780476946801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH6)) = q11EdgeS001G015082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F01AtanDown ^ 2) 5 0 q11EdgeS001G015082F01AtanH6 q11EdgeS001G015082F01AtanH5 q11EdgeS001G015082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93e570cfa284086a : q11EdgeS001G015082F01AtanH4 = N3.frac (13291409066457896629246727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanH4_exact : hsum (-q11EdgeS001G015082F01AtanDown ^ 2) 4 2 = q11EdgeS001G015082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge8 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (-752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F01AtanH4 = N3.frac (13291409066457896629246727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93e570cfa284086a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-752772144780476946801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-752772144780476946801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH5) = N3.frac (-752772144780476946801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-752772144780476946801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291409066457896629246727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH5)) = N3.frac (13291409066457896629246727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291409066457896629246727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291409066457896629246727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH5)) = q11EdgeS001G015082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F01AtanDown ^ 2) 4 1 q11EdgeS001G015082F01AtanH5 q11EdgeS001G015082F01AtanH4 q11EdgeS001G015082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21043b98be69a1da : q11EdgeS001G015082F01AtanH3 = N3.frac (16068736030909844843141932677151503716127882795815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanH3_exact : hsum (-q11EdgeS001G015082F01AtanDown ^ 2) 3 3 = q11EdgeS001G015082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge8 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (-752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F01AtanH3 = N3.frac (16068736030909844843141932677151503716127882795815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21043b98be69a1da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F01AtanH4 = N3.frac (13291409066457896629246727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93e570cfa284086a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-752772144780476946801 : Int) * (13291409066457896629246727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1111711390012465299800068961087071441053596703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH4) = N3.frac (-1111711390012465299800068961087071441053596703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1111711390012465299800068961087071441053596703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068736030909844843141932677151503716127882795815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH4)) = N3.frac (16068736030909844843141932677151503716127882795815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068736030909844843141932677151503716127882795815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068736030909844843141932677151503716127882795815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH4)) = q11EdgeS001G015082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F01AtanDown ^ 2) 3 2 q11EdgeS001G015082F01AtanH4 q11EdgeS001G015082F01AtanH3 q11EdgeS001G015082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_299f484a06e67c07 : q11EdgeS001G015082F01AtanH2 = N3.frac (135986743503506096716865732401089970480491404802500380439544167165029533677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanH2_exact : hsum (-q11EdgeS001G015082F01AtanDown ^ 2) 2 4 = q11EdgeS001G015082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge8 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (-752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F01AtanH2 = N3.frac (135986743503506096716865732401089970480491404802500380439544167165029533677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_299f484a06e67c07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F01AtanH3 = N3.frac (16068736030909844843141932677151503716127882795815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21043b98be69a1da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-752772144780476946801 : Int) * (16068736030909844843141932677151503716127882795815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12096096885899332209635031222951047644971051384455867163902066900437815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH3) = N3.frac (-12096096885899332209635031222951047644971051384455867163902066900437815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12096096885899332209635031222951047644971051384455867163902066900437815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135986743503506096716865732401089970480491404802500380439544167165029533677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH3)) = N3.frac (135986743503506096716865732401089970480491404802500380439544167165029533677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135986743503506096716865732401089970480491404802500380439544167165029533677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135986743503506096716865732401089970480491404802500380439544167165029533677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH3)) = q11EdgeS001G015082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F01AtanDown ^ 2) 2 3 q11EdgeS001G015082F01AtanH3 q11EdgeS001G015082F01AtanH2 q11EdgeS001G015082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f2012f434bc9460e : q11EdgeS001G015082F01AtanH1 = N3.frac (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanH1_exact : hsum (-q11EdgeS001G015082F01AtanDown ^ 2) 1 5 = q11EdgeS001G015082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge8 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (-752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F01AtanH1 = N3.frac (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2012f434bc9460e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F01AtanH2 = N3.frac (135986743503506096716865732401089970480491404802500380439544167165029533677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_299f484a06e67c07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-752772144780476946801 : Int) * (135986743503506096716865732401089970480491404802500380439544167165029533677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-102367032568846874317653538543967142002161623851867258498670170435610057842506099831217766917277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH2) = N3.frac (-102367032568846874317653538543967142002161623851867258498670170435610057842506099831217766917277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-102367032568846874317653538543967142002161623851867258498670170435610057842506099831217766917277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH2)) = N3.frac (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH2)) = q11EdgeS001G015082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F01AtanDown ^ 2) 1 4 q11EdgeS001G015082F01AtanH2 q11EdgeS001G015082F01AtanH1 q11EdgeS001G015082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b45f21edec62a4c1 : q11EdgeS001G015082F01AtanH0 = N3.frac (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanH0_exact : hsum (-q11EdgeS001G015082F01AtanDown ^ 2) 0 6 = q11EdgeS001G015082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge8 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (-752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F01AtanH0 = N3.frac (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b45f21edec62a4c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F01AtanH1 = N3.frac (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2012f434bc9460e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-752772144780476946801 : Int) * (822047907731843841099130396259645662696034756235755714654115008500247764252019093459346750169829929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-206271588871867902162695782357036179278965473672410235818897096430480396544060835469257041842494020119069455737116869043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH1) = N3.frac (-206271588871867902162695782357036179278965473672410235818897096430480396544060835469257041842494020119069455737116869043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-206271588871867902162695782357036179278965473672410235818897096430480396544060835469257041842494020119069455737116869043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH1)) = N3.frac (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F01AtanDown ^ 2)) * q11EdgeS001G015082F01AtanH1)) = q11EdgeS001G015082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F01AtanDown ^ 2) 0 5 q11EdgeS001G015082F01AtanH1 q11EdgeS001G015082F01AtanH0 q11EdgeS001G015082F01AtanH1_exact hBridge33
theorem q11EdgeS001G015082F01AtanP0_exact : (q11EdgeS001G015082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9282ef8f8ad667c : q11EdgeS001G015082F01AtanP1 = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanP1_exact : (q11EdgeS001G015082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G015082F01AtanP1 = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9282ef8f8ad667c
  have hBridge2 : q11EdgeS001G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge10 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (752772144780476946801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01AtanP0 * (q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752772144780476946801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (752772144780476946801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F01AtanP0 * (q11EdgeS001G015082F01AtanDown ^ 2)) = q11EdgeS001G015082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01AtanDown ^ 2) 0 q11EdgeS001G015082F01AtanP0 q11EdgeS001G015082F01AtanP1 q11EdgeS001G015082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f9585e09b8c5e9d : q11EdgeS001G015082F01AtanP2 = N3.frac (566665901957399345781069687175810984133601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanP2_exact : (q11EdgeS001G015082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G015082F01AtanP2 = N3.frac (566665901957399345781069687175810984133601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f9585e09b8c5e9d
  have hBridge2 : q11EdgeS001G015082F01AtanP1 = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9282ef8f8ad667c
  have hBridge3 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge10 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (752772144780476946801 : Int) * (752772144780476946801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (566665901957399345781069687175810984133601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01AtanP1 * (q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (566665901957399345781069687175810984133601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566665901957399345781069687175810984133601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (566665901957399345781069687175810984133601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F01AtanP1 * (q11EdgeS001G015082F01AtanDown ^ 2)) = q11EdgeS001G015082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01AtanDown ^ 2) 1 q11EdgeS001G015082F01AtanP1 q11EdgeS001G015082F01AtanP2 q11EdgeS001G015082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae92b72524640ce9 : q11EdgeS001G015082F01AtanP3 = N3.frac (426570306390434975203759033994228669495789948608215962753560401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanP3_exact : (q11EdgeS001G015082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G015082F01AtanP3 = N3.frac (426570306390434975203759033994228669495789948608215962753560401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae92b72524640ce9
  have hBridge2 : q11EdgeS001G015082F01AtanP2 = N3.frac (566665901957399345781069687175810984133601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f9585e09b8c5e9d
  have hBridge3 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge10 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (566665901957399345781069687175810984133601 : Int) * (752772144780476946801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (426570306390434975203759033994228669495789948608215962753560401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01AtanP2 * (q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (426570306390434975203759033994228669495789948608215962753560401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426570306390434975203759033994228669495789948608215962753560401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (426570306390434975203759033994228669495789948608215962753560401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F01AtanP2 * (q11EdgeS001G015082F01AtanDown ^ 2)) = q11EdgeS001G015082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01AtanDown ^ 2) 2 q11EdgeS001G015082F01AtanP2 q11EdgeS001G015082F01AtanP3 q11EdgeS001G015082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_474e51a3c6a36522 : q11EdgeS001G015082F01AtanP4 = N3.frac (321110244441192927704294313356558392872549958410551209510386900647799302564617227201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanP4_exact : (q11EdgeS001G015082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G015082F01AtanP4 = N3.frac (321110244441192927704294313356558392872549958410551209510386900647799302564617227201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_474e51a3c6a36522
  have hBridge2 : q11EdgeS001G015082F01AtanP3 = N3.frac (426570306390434975203759033994228669495789948608215962753560401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae92b72524640ce9
  have hBridge3 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge10 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426570306390434975203759033994228669495789948608215962753560401 : Int) * (752772144780476946801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (321110244441192927704294313356558392872549958410551209510386900647799302564617227201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01AtanP3 * (q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (321110244441192927704294313356558392872549958410551209510386900647799302564617227201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321110244441192927704294313356558392872549958410551209510386900647799302564617227201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (321110244441192927704294313356558392872549958410551209510386900647799302564617227201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F01AtanP3 * (q11EdgeS001G015082F01AtanDown ^ 2)) = q11EdgeS001G015082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01AtanDown ^ 2) 3 q11EdgeS001G015082F01AtanP3 q11EdgeS001G015082F01AtanP4 q11EdgeS001G015082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7751867dada17636 : q11EdgeS001G015082F01AtanP5 = N3.frac (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanP5_exact : (q11EdgeS001G015082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G015082F01AtanP5 = N3.frac (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7751867dada17636
  have hBridge2 : q11EdgeS001G015082F01AtanP4 = N3.frac (321110244441192927704294313356558392872549958410551209510386900647799302564617227201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_474e51a3c6a36522
  have hBridge3 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge10 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321110244441192927704294313356558392872549958410551209510386900647799302564617227201 : Int) * (752772144780476946801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01AtanP4 * (q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F01AtanP4 * (q11EdgeS001G015082F01AtanDown ^ 2)) = q11EdgeS001G015082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01AtanDown ^ 2) 4 q11EdgeS001G015082F01AtanP4 q11EdgeS001G015082F01AtanP5 q11EdgeS001G015082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7495f7d6276218db : q11EdgeS001G015082F01AtanP6 = N3.frac (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanP6_exact : (q11EdgeS001G015082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G015082F01AtanP6 = N3.frac (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7495f7d6276218db
  have hBridge2 : q11EdgeS001G015082F01AtanP5 = N3.frac (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7751867dada17636
  have hBridge3 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27436693401 : Int) * (27436693401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752772144780476946801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F01AtanDown ^ 2) = (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanDown) := pow_two q11EdgeS001G015082F01AtanDown
  have hBridge10 : (q11EdgeS001G015082F01AtanDown ^ 2) = N3.frac (752772144780476946801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241722847418980025273583666881266249728697199478260697668533676332283312187091337364881551443083007134001 : Int) * (752772144780476946801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F01AtanP5 * (q11EdgeS001G015082F01AtanDown ^ 2)) = N3.frac (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F01AtanP5 * (q11EdgeS001G015082F01AtanDown ^ 2)) = q11EdgeS001G015082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F01AtanDown ^ 2) 5 q11EdgeS001G015082F01AtanP5 q11EdgeS001G015082F01AtanP6 q11EdgeS001G015082F01AtanP5_exact hBridge19
def q11EdgeS001G015082F01AtanSeries : QI := ⟨((32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Rat) / (385 * 2 ^ 520)), ((32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS001G015082F01AtanShifted : QI := ⟨((32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Rat) / (385 * 2 ^ 520)), ((32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS001G015082F01AtanPositive : QI := ⟨((38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071 : Rat) / (7343292236328125 * 2 ^ 520)), ((38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS001G015082F01AtanValue : QI := ⟨((424919456349 : Rat) / 274877906944), ((849838912699 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c3ff169c3d484abd : q11EdgeS001G015082F01AtanSeries.lo = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8f2414c17f767c2 : q11EdgeS001G015082F01AtanSeries.hi = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanSeries_exact : atser q11EdgeS001G015082F01AtanRatio = q11EdgeS001G015082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082F01AtanRatio q11EdgeS001G015082F01AtanDown q11EdgeS001G015082F01AtanUp q11EdgeS001G015082F01AtanH0 q11EdgeS001G015082F01AtanP6 q11EdgeS001G015082F01AtanSeries
    q11EdgeS001G015082F01AtanDown_exact q11EdgeS001G015082F01AtanUp_exact q11EdgeS001G015082F01AtanH0_exact q11EdgeS001G015082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F01AtanDown = N3.frac (27436693401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082F01AtanUp = N3.frac (13718346701) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082F01AtanH0 = N3.frac (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b45f21edec62a4c1
  have hBridge7 : q11EdgeS001G015082F01AtanP6 = N3.frac (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7495f7d6276218db
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27436693401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27436693401 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27436693401 : Int) * (993959931474587939115366185438802535437657764765578642203984955171718854079939799096944203971010571082703651753770668080717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27270973892747239108320757197727335813384453441440161844504614115463179505562366212360394800356623730926056707311281765797569449248517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanH0) = N3.frac (27270973892747239108320757197727335813384453441440161844504614115463179505562366212360394800356623730926056707311281765797569449248517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27436693401 : Int) * (181962226294029569843979276824724983290223353551067171615110056359108268164966510596693756457314491401538669006494801955280801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4992441813392669784637174824037684182678706352190654583960024595196683907406275040674304160210301644418267241176819158947254649898694201 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanP6) = N3.frac (4992441813392669784637174824037684182678706352190654583960024595196683907406275040674304160210301644418267241176819158947254649898694201) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4992441813392669784637174824037684182678706352190654583960024595196683907406275040674304160210301644418267241176819158947254649898694201 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (384033985645589983433628832618283398667592796322358044920001891938206454415867310821100320016177049570635941628986089149788819222976477 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanP6) / (13 : Rat)) = N3.frac (384033985645589983433628832618283398667592796322358044920001891938206454415867310821100320016177049570635941628986089149788819222976477) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((27270973892747239108320757197727335813384453441440161844504614115463179505562366212360394800356623730926056707311281765797569449248517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (384033985645589983433628832618283398667592796322358044920001891938206454415867310821100320016177049570635941628986089149788819222976477 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanH0) - ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanP6) / (13 : Rat))) = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((27270973892747239108320757197727335813384453441440161844504614115463179505562366212360394800356623730926056707311281765797569449248517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (384033985645589983433628832618283398667592796322358044920001891938206454415867310821100320016177049570635941628986089149788819222976477 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (32968584464978610376296261618048574378557004762181859164353718333776027839080964381770779493243169319487643064237482369643619566104975267126207023228324684637 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanH0) + ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanP6) / (13 : Rat))) = N3.frac (32968584464978610376296261618048574378557004762181859164353718333776027839080964381770779493243169319487643064237482369643619566104975267126207023228324684637) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13718346701 : Int) * 1099511627776 - (27436693401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082F01AtanUp - q11EdgeS001G015082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((32968584464978610376296261618048574378557004762181859164353718333776027839080964381770779493243169319487643064237482369643619566104975267126207023228324684637 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanH0) + ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F01AtanUp - q11EdgeS001G015082F01AtanDown)) = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082F01AtanSeries.lo = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3ff169c3d484abd
  have hBridge52 : q11EdgeS001G015082F01AtanSeries.hi = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8f2414c17f767c2
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanH0) - ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanP6) / (13 : Rat))) = q11EdgeS001G015082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanH0) + ((q11EdgeS001G015082F01AtanDown * q11EdgeS001G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F01AtanUp - q11EdgeS001G015082F01AtanDown)) = q11EdgeS001G015082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_03a056e8baf38e8f : q11EdgeS001G015082F01AtanShifted.lo = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cefac34922f50220 : q11EdgeS001G015082F01AtanShifted.hi = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanShifted_exact : atanS q11EdgeS001G015082F01AtanReduced = q11EdgeS001G015082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082F01AtanReduced q11EdgeS001G015082F01AtanRatio q11EdgeS001G015082F01AtanIndex q11EdgeS001G015082F01AtanSeries q11EdgeS001G015082F01AtanShifted
    q11EdgeS001G015082F01AtanIndex_exact q11EdgeS001G015082F01AtanRatio_exact q11EdgeS001G015082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F01AtanSeries.lo = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3ff169c3d484abd
  have hBridge5 : q11EdgeS001G015082F01AtanSeries.hi = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8f2414c17f767c2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082F01AtanSeries.lo) = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082F01AtanSeries.hi) = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082F01AtanShifted.lo = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03a056e8baf38e8f
  have hBridge17 : q11EdgeS001G015082F01AtanShifted.hi = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cefac34922f50220
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082F01AtanSeries.lo) = q11EdgeS001G015082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082F01AtanSeries.hi) = q11EdgeS001G015082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ac269b93f2a50e0 : q11EdgeS001G015082F01AtanPositive.lo = N3.frac (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_feda00232139b5e7 : q11EdgeS001G015082F01AtanPositive.hi = N3.frac (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F01AtanPositive_exact : atanP q11EdgeS001G015082F01AtanMagnitude = q11EdgeS001G015082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082F01AtanMagnitude q11EdgeS001G015082F01AtanReduced q11EdgeS001G015082F01AtanShifted q11EdgeS001G015082F01AtanPositive
    q11EdgeS001G015082F01AtanReduced_exact q11EdgeS001G015082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F01AtanMagnitude = N3.frac (19544244191189838582941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (19544244191189838582941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19056546360539838582940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082F01AtanShifted.lo = N3.frac (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03a056e8baf38e8f
  have hBridge24 : q11EdgeS001G015082F01AtanShifted.hi = N3.frac (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cefac34922f50220
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (32968584466180483568167918627130489312027373789895069449279732226856803268536732501216389256989487169167087473134015738125361115919722737762733013071246402397 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F01AtanShifted.hi) = N3.frac (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (32968584464978610376000555449101470091313110561065780947379671880607812144492562924978360523342951490155395817825026041474229891050655978480869632426632797347 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F01AtanShifted.lo) = N3.frac (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082F01AtanPositive.lo = N3.frac (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ac269b93f2a50e0
  have hBridge46 : q11EdgeS001G015082F01AtanPositive.hi = N3.frac (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feda00232139b5e7
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F01AtanShifted.hi) = q11EdgeS001G015082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F01AtanShifted.lo) = q11EdgeS001G015082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082F01AtanValue_exact : atanI q11EdgeS001G015082F01AtanArgument = q11EdgeS001G015082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082F01AtanArgument q11EdgeS001G015082F01AtanMagnitude q11EdgeS001G015082F01AtanPositive q11EdgeS001G015082F01AtanValue
    q11EdgeS001G015082F01AtanMagnitude_exact q11EdgeS001G015082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F01AtanArgument = N3.frac (19544244191189838582941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (19544244191189838582941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19544244191189838582941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F01AtanPositive.lo = N3.frac (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ac269b93f2a50e0
  have hBridge10 : q11EdgeS001G015082F01AtanPositive.hi = N3.frac (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feda00232139b5e7
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1699677825396 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18862225508674139050846366929736039427991754186870832093141614981234732590036211260415255416743795713910085152366273107919261181977761277859743257028432659146262809826820096 rfl
  have hInt13 : (38963264716397607218254563590799904403397187891511365303312067494708398031290980200191220399104354857735330167691902131607567199924898205686675615479093634388840411574298071 : Int) * 1099511627776 < ((1699677825396 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6342882172126153348255193735836474044076389567660766785879728553105497642279782812185924294165666296151742315415939438851711693425556248650886405409762540853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS001G015082F01AtanPositive.lo) = N3.frac (1699677825396) 1099511627776 := root129_rdn_cert (1699677825396 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1699677825398 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18862225653442091758974392022321697581309852088893058010386946084112557145632159020738898034768058618993679687914756113626862799984041870314465135589875726716909856564969471 rfl
  have hInt17 : (38963264716420531130279533281616873913883492036331485723262970277580348611517617862233916666187842933548235580546013606709358179779164698246921001490109352366738103343520297 : Int) * 1099511627776 ≤ (1699677825398 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6342882027358200640127168643250815890758291665638540868634397450227673086683835051862281676141403391068147779867456433144110075419275656196164526848319473283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS001G015082F01AtanPositive.hi) = N3.frac (1699677825398) 1099511627776 := root129_rup_cert (1699677825398 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082F01AtanValue.lo = N3.frac (424919456349) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G015082F01AtanValue.hi = N3.frac (849838912699) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699677825396 : Int) * 274877906944 = (424919456349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082F01AtanPositive.lo) = q11EdgeS001G015082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699677825398 : Int) * 549755813888 = (849838912699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082F01AtanPositive.hi) = q11EdgeS001G015082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082F01 : EV := ⟨⟨((214671506547 : Rat) / 137438953472), ((1717372052381 : Rat) / 1099511627776)⟩, ⟨((2994501400133 : Rat) / 2199023255552), ((2994501400135 : Rat) / 2199023255552)⟩, ⟨((424919456349 : Rat) / 274877906944), ((849838912699 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G015082F01AtU_exact : edge q11EdgeS001G015082F01U q11EdgeS001G015082Y = q11EdgeS001G015082F01 := by
  refine q11Edge082_exact q11EdgeS001G015082F01U q11EdgeS001G015082Y q11EdgeS001G015082F01LogArgument q11EdgeS001G015082F01AtanArgument q11EdgeS001G015082F01LogValue q11EdgeS001G015082F01AtanValue q11EdgeS001G015082F01
    q11EdgeS001G015082F01LogArgument_exact q11EdgeS001G015082F01AtanArgument_exact q11EdgeS001G015082F01LogValue_exact q11EdgeS001G015082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F01U = N3.frac (19544244191189838582941) (5009071115120639045000) := rfl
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
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (19544244191189838582941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19544244191189838582941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082F01LogValue.lo = N3.frac (2994501400133) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082F01LogValue.hi = N3.frac (2994501400135) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2994501400133 : Int) * (2199023255552 : Int) = (2994501400133 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.lo) = N3.frac (2994501400133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2994501400135 : Int) * (2199023255552 : Int) = (2994501400135 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.hi) = N3.frac (2994501400135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082F01AtanValue.lo = N3.frac (424919456349) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G015082F01AtanValue.hi = N3.frac (849838912699) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2994501400133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795478144581 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.lo) - (1 : Rat)) = N3.frac (795478144581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19544244191189838582941 : Int) * (795478144581 : Int) * (11015063870864074645962584227840000 : Int) = (15547019106445679822698792958192721 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.lo) - (1 : Rat))) = N3.frac (15547019106445679822698792958192721) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (424919456349 : Int) * (2151379662278139579289567232 : Int) = (323800464159976045776328125 : Int) * 1001814223024127809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.lo) = N3.frac (323800464159976045776328125) (2151379662278139579289567232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15547019106445679822698792958192721 : Int) * 2151379662278139579289567232 + (323800464159976045776328125 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (17204877482944757177073592958192721 : Int) * 11015063870864074645962584227840000 * 2151379662278139579289567232 := rfl
  have hBridge57 : ((q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.lo)) = N3.frac (17204877482944757177073592958192721) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2994501400135 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795478144583 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.hi) - (1 : Rat)) = N3.frac (795478144583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19544244191189838582941 : Int) * (795478144583 : Int) * (11015063870864074645962584227840000 : Int) = (15547019106484768311081172635358603 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.hi) - (1 : Rat))) = N3.frac (15547019106484768311081172635358603) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (849838912699 : Int) * (4302759324556279158579134464 : Int) = (647600928320714119413046875 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.hi) = N3.frac (647600928320714119413046875) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15547019106484768311081172635358603 : Int) * 4302759324556279158579134464 + (647600928320714119413046875 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (17204877482985796456778572635358603 : Int) * 11015063870864074645962584227840000 * 4302759324556279158579134464 := rfl
  have hBridge77 : ((q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.hi)) = N3.frac (17204877482985796456778572635358603) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1717372052376 : Int) * 11015063870864074645962584227840000 ≤ (17204877482944757177073592958192721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676738386416004136981784476778496 rfl
  have hInt80 : (17204877482944757177073592958192721 : Int) * 1099511627776 < ((1717372052376 : Int)+1) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10338325484448070508980799751061503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.lo))) = N3.frac (1717372052376) 1099511627776 := root129_rdn_cert (1717372052376 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1717372052381 : Int)-1) * 11015063870864074645962584227840000 < (17204877482985796456778572635358603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1739648134136471446789343756156927 rfl
  have hInt84 : (17204877482985796456778572635358603 : Int) * 1099511627776 ≤ (1717372052381 : Int) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9275415736727603199173240471683072 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.hi))) = N3.frac (1717372052381) 1099511627776 := root129_rup_cert (1717372052381 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082F01.g.lo = N3.frac (214671506547) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1717372052376 : Int) * 137438953472 = (214671506547 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.lo))) = q11EdgeS001G015082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082F01.g.hi = N3.frac (1717372052381) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1717372052381 : Int) * 1099511627776 = (1717372052381 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F01AtanValue.hi))) = q11EdgeS001G015082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082F01.l.lo = N3.frac (2994501400133) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2994501400133 : Int) * 2199023255552 = (2994501400133 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.lo) = q11EdgeS001G015082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082F01.l.hi = N3.frac (2994501400135) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2994501400135 : Int) * 2199023255552 = (2994501400135 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F01LogValue.hi) = q11EdgeS001G015082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082F01.a.lo = N3.frac (424919456349) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424919456349 : Int) * 274877906944 = (424919456349 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G015082F01AtanValue.lo = q11EdgeS001G015082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082F01.a.hi = N3.frac (849838912699) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849838912699 : Int) * 549755813888 = (849838912699 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G015082F01AtanValue.hi = q11EdgeS001G015082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082F01_exact : edge (q11EdgeS001G015082X + frequencyEdge 1) q11EdgeS001G015082Y = q11EdgeS001G015082F01 := by
  rw [q11EdgeS001G015082F01U_exact]
  exact q11EdgeS001G015082F01AtU_exact

end Li2Lean.P0.Q11Data
end
