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
def q11EdgeS001G015082F04U : Rat := ((34571457536551755717941 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082F04LogArgument : Rat := ((1195423525375621906121811884079032588349279481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082F04AtanArgument : Rat := ((34571457536551755717941 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082F04U_exact : q11EdgeS001G015082X + frequencyEdge 4 = q11EdgeS001G015082F04U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 2 + (9 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (34571457536551755717941 : Int) * 5009071115120639045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G015082X + frequencyEdge 4) = N3.frac (34571457536551755717941) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082F04U = N3.frac (34571457536551755717941) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34571457536551755717941 : Int) * 5009071115120639045000 = (34571457536551755717941 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X + frequencyEdge 4) = q11EdgeS001G015082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082F04LogArgument_exact : q11EdgeS001G015082F04U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082F04LogArgument := by
  have hBridge1 : q11EdgeS001G015082F04U = N3.frac (34571457536551755717941) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34571457536551755717941 : Int) * (34571457536551755717941 : Int) * (25090793436335922336315924129178512025000000 : Int) = (1195185676201601190042389384079032588349279481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082F04U * q11EdgeS001G015082F04U) = N3.frac (1195185676201601190042389384079032588349279481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04U ^ 2) = (q11EdgeS001G015082F04U * q11EdgeS001G015082F04U) := pow_two q11EdgeS001G015082F04U
  have hBridge8 : (q11EdgeS001G015082F04U ^ 2) = N3.frac (1195185676201601190042389384079032588349279481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1195185676201601190042389384079032588349279481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (1195423525375621906121811884079032588349279481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082F04U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (1195423525375621906121811884079032588349279481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082F04LogArgument = N3.frac (1195423525375621906121811884079032588349279481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1195423525375621906121811884079032588349279481 : Int) * 25090793436335922336315924129178512025000000 = (1195423525375621906121811884079032588349279481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082F04U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082F04AtanArgument_exact : q11EdgeS001G015082F04U / q11EdgeS001G015082Y = q11EdgeS001G015082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G015082F04U = N3.frac (34571457536551755717941) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34571457536551755717941 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (34571457536551755717941 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082F04U / q11EdgeS001G015082Y) = N3.frac (34571457536551755717941) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082F04AtanArgument = N3.frac (34571457536551755717941) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34571457536551755717941 : Int) * 487697830650000000000 = (34571457536551755717941 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082F04U / q11EdgeS001G015082Y) = q11EdgeS001G015082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082F04LogK : Int := 6
def q11EdgeS001G015082F04LogDown : Rat := ((409258077819 : Rat) / 549755813888)
def q11EdgeS001G015082F04LogUp : Rat := ((818516155639 : Rat) / 1099511627776)
def q11EdgeS001G015082F04LogY : Rat := ((-140497736069 : Rat) / 959013891707)
theorem q11EdgeS001G015082F04LogK_exact : logRed q11EdgeS001G015082F04LogArgument = q11EdgeS001G015082F04LogK := by
  have hBridge1 : q11EdgeS001G015082F04LogArgument = N3.frac (1195423525375621906121811884079032588349279481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1684831075743231041241879614474077367241079 : Int) * 1195423525375621906121811884079032588349279481 + (80271941552498681541805695226966326619352579 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082F04LogArgument.num = (1195423525375621906121811884079032588349279481 : Int) ∧ q11EdgeS001G015082F04LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (-1684831075743231041241879614474077367241079) (80271941552498681541805695226966326619352579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1195423525375621906121811884079032588349279481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1195423525375621906121811884079032588349279481 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1195423525375621906121811884079032588349279481 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802905389962749514762109572133712384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1195423525375621906121811884079032588349279481 : Int) * 1 * (802905389962749514762109572133712384800000000 : Int) = (1195423525375621906121811884079032588349279481 : Int) * 25090793436335922336315924129178512025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082F04LogArgument / pow2z (5 : Int)) = N3.frac (1195423525375621906121811884079032588349279481) (802905389962749514762109572133712384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (802905389962749514762109572133712384800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802905389962749514762109572133712384799999999 rfl
  have hInt41 : (4 : Int) * 802905389962749514762109572133712384800000000 < (1195423525375621906121811884079032588349279481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374649016275867659316997363702248225847838442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G015082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1195423525375621906121811884079032588349279481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G015082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G015082F04LogDown_exact : rdn (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK) = q11EdgeS001G015082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogArgument = N3.frac (1195423525375621906121811884079032588349279481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1605810779925499029524219144267424769600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195423525375621906121811884079032588349279481 : Int) * 1 * (1605810779925499029524219144267424769600000000 : Int) = (1195423525375621906121811884079032588349279481 : Int) * 25090793436335922336315924129178512025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK) = N3.frac (1195423525375621906121811884079032588349279481) (1605810779925499029524219144267424769600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1605810779925499029524219144267424769600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818516155638 : Int) * 1605810779925499029524219144267424769600000000 ≤ (1195423525375621906121811884079032588349279481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796554133453529822583911639896923986266464256 rfl
  have hInt18 : (1195423525375621906121811884079032588349279481 : Int) * 1099511627776 < ((818516155638 : Int)+1) * 1605810779925499029524219144267424769600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809256646471969206940307504370500783333535743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK)) = N3.frac (818516155638) 1099511627776 := root129_rdn_cert (818516155638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F04LogDown = N3.frac (409258077819) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818516155638 : Int) * 549755813888 = (409258077819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK)) = q11EdgeS001G015082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F04LogUp_exact : rup (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK) = q11EdgeS001G015082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogArgument = N3.frac (1195423525375621906121811884079032588349279481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1605810779925499029524219144267424769600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195423525375621906121811884079032588349279481 : Int) * 1 * (1605810779925499029524219144267424769600000000 : Int) = (1195423525375621906121811884079032588349279481 : Int) * 25090793436335922336315924129178512025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK) = N3.frac (1195423525375621906121811884079032588349279481) (1605810779925499029524219144267424769600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1605810779925499029524219144267424769600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818516155639 : Int)-1) * 1605810779925499029524219144267424769600000000 < (1195423525375621906121811884079032588349279481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796554133453529822583911639896923986266464255 rfl
  have hInt18 : (1195423525375621906121811884079032588349279481 : Int) * 1099511627776 ≤ (818516155639 : Int) * 1605810779925499029524219144267424769600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 809256646471969206940307504370500783333535744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK)) = N3.frac (818516155639) 1099511627776 := root129_rup_cert (818516155639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F04LogUp = N3.frac (818516155639) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818516155639 : Int) * 1099511627776 = (818516155639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082F04LogArgument / pow2z q11EdgeS001G015082F04LogK)) = q11EdgeS001G015082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F04LogY_exact : logCoordinate q11EdgeS001G015082F04LogDown = q11EdgeS001G015082F04LogY := by
  have hBridge1 : q11EdgeS001G015082F04LogDown = N3.frac (409258077819) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409258077819 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140497736069 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082F04LogDown - (1 : Rat)) = N3.frac (-140497736069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409258077819 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959013891707 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082F04LogDown + (1 : Rat)) = N3.frac (959013891707) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140497736069 : Int) * 549755813888 * (959013891707 : Int) = (-140497736069 : Int) * 549755813888 * (959013891707 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082F04LogDown - (1 : Rat)) / (q11EdgeS001G015082F04LogDown + (1 : Rat))) = N3.frac (-140497736069) (959013891707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082F04LogDown = ((q11EdgeS001G015082F04LogDown - (1 : Rat)) / (q11EdgeS001G015082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082F04LogDown = N3.frac (-140497736069) (959013891707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt23 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140497736069 : Int) * 959013891707 = (-140497736069 : Int) * 959013891707 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082F04LogDown = q11EdgeS001G015082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082F04LogH0 : Rat := ((2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412 : Rat) / 2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785)
def q11EdgeS001G015082F04LogH1 : Rat := ((837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307 : Rat) / 2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465)
def q11EdgeS001G015082F04LogH2 : Rat := ((547521904533054901180391435872346116872406317129160260602322243274819764832 : Rat) / 2695582497617977929248759559107121105132493533147803578901433199097766904785)
def q11EdgeS001G015082F04LogH3 : Rat := ((85162810958416231872991139842450686152311505467775 : Rat) / 586182470870190445901131183871502969180341232837093)
def q11EdgeS001G015082F04LogH4 : Rat := ((10294440613921690209267188 : Rat) / 91051056804213546814011051)
def q11EdgeS001G015082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F04LogP1 : Rat := ((19739613840514383572761 : Rat) / 919707644487005523373849)
def q11EdgeS001G015082F04LogP2 : Rat := ((389652354572627011784147955684406370981163121 : Rat) / 845862151327836141271473569800148584675817074801)
def q11EdgeS001G015082F04LogP3 : Rat := ((7691587011310846217252013936210599947193121170669875719211313347081 : Rat) / 777945886758435188816380825139140290081527715194171307042260663520279049)
def q11EdgeS001G015082F04LogP4 : Rat := ((151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641 : Rat) / 715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601)
def q11EdgeS001G015082F04LogP5 : Rat := ((2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801 : Rat) / 658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249)
def q11EdgeS001G015082F04LogP6 : Rat := ((59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561 : Rat) / 605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401)
theorem q11EdgeS001G015082F04LogH6_exact : hsum (q11EdgeS001G015082F04LogY ^ 2) 6 0 = q11EdgeS001G015082F04LogH6 := by
  have hBridge1 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt2 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge6 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge8 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082F04LogH5_exact : hsum (q11EdgeS001G015082F04LogY ^ 2) 5 1 = q11EdgeS001G015082F04LogH5 := by
  have hBridge1 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt2 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge6 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge8 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19739613840514383572761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919707644487005523373849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH6)) = q11EdgeS001G015082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 5 0 q11EdgeS001G015082F04LogH6 q11EdgeS001G015082F04LogH5 q11EdgeS001G015082F04LogH6_exact hBridge32
theorem q11EdgeS001G015082F04LogH4_exact : hsum (q11EdgeS001G015082F04LogY ^ 2) 4 2 = q11EdgeS001G015082F04LogH4 := by
  have hBridge1 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt2 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge6 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge8 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogH4 = N3.frac (10294440613921690209267188) (91051056804213546814011051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10116784089357060757112339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19739613840514383572761 : Int) * (1 : Int) * (10116784089357060757112339 : Int) = (19739613840514383572761 : Int) * 919707644487005523373849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH5) = N3.frac (19739613840514383572761) (10116784089357060757112339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10116784089357060757112339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91051056804213546814011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10116784089357060757112339 + (19739613840514383572761 : Int) * 9) * (91051056804213546814011051 : Int) = (10294440613921690209267188 : Int) * 9 * 10116784089357060757112339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH5)) = N3.frac (10294440613921690209267188) (91051056804213546814011051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91051056804213546814011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91051056804213546814011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10294440613921690209267188 : Int) * 91051056804213546814011051 = (10294440613921690209267188 : Int) * 91051056804213546814011051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH5)) = q11EdgeS001G015082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 4 1 q11EdgeS001G015082F04LogH5 q11EdgeS001G015082F04LogH4 q11EdgeS001G015082F04LogH5_exact hBridge32
theorem q11EdgeS001G015082F04LogH3_exact : hsum (q11EdgeS001G015082F04LogY ^ 2) 3 3 = q11EdgeS001G015082F04LogH3 := by
  have hBridge1 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt2 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge6 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge8 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogH3 = N3.frac (85162810958416231872991139842450686152311505467775) (586182470870190445901131183871502969180341232837093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F04LogH4 = N3.frac (10294440613921690209267188) (91051056804213546814011051) := rfl
  have hInt19 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91051056804213546814011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83740352981455777985875883410214709882905890405299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19739613840514383572761 : Int) * (10294440613921690209267188 : Int) * (83740352981455777985875883410214709882905890405299 : Int) = (203208282422921983873608061747996609915087866068 : Int) * 919707644487005523373849 * 91051056804213546814011051 := rfl
  have hBridge23 : ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH4) = N3.frac (203208282422921983873608061747996609915087866068) (83740352981455777985875883410214709882905890405299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83740352981455777985875883410214709882905890405299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (586182470870190445901131183871502969180341232837093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83740352981455777985875883410214709882905890405299 + (203208282422921983873608061747996609915087866068 : Int) * 7) * (586182470870190445901131183871502969180341232837093 : Int) = (85162810958416231872991139842450686152311505467775 : Int) * 7 * 83740352981455777985875883410214709882905890405299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH4)) = N3.frac (85162810958416231872991139842450686152311505467775) (586182470870190445901131183871502969180341232837093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586182470870190445901131183871502969180341232837093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (586182470870190445901131183871502969180341232837093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85162810958416231872991139842450686152311505467775 : Int) * 586182470870190445901131183871502969180341232837093 = (85162810958416231872991139842450686152311505467775 : Int) * 586182470870190445901131183871502969180341232837093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH4)) = q11EdgeS001G015082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 3 2 q11EdgeS001G015082F04LogH4 q11EdgeS001G015082F04LogH3 q11EdgeS001G015082F04LogH4_exact hBridge32
theorem q11EdgeS001G015082F04LogH2_exact : hsum (q11EdgeS001G015082F04LogY ^ 2) 2 4 = q11EdgeS001G015082F04LogH2 := by
  have hBridge1 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt2 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge6 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge8 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogH2 = N3.frac (547521904533054901180391435872346116872406317129160260602322243274819764832) (2695582497617977929248759559107121105132493533147803578901433199097766904785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F04LogH3 = N3.frac (85162810958416231872991139842450686152311505467775) (586182470870190445901131183871502969180341232837093) := rfl
  have hInt19 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (586182470870190445901131183871502969180341232837093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (539116499523595585849751911821424221026498706629560715780286639819553380957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19739613840514383572761 : Int) * (85162810958416231872991139842450686152311505467775 : Int) * (539116499523595585849751911821424221026498706629560715780286639819553380957 : Int) = (1681081001891863066127904810184379169181522099919908964407120691053276775 : Int) * 919707644487005523373849 * 586182470870190445901131183871502969180341232837093 := rfl
  have hBridge23 : ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH3) = N3.frac (1681081001891863066127904810184379169181522099919908964407120691053276775) (539116499523595585849751911821424221026498706629560715780286639819553380957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (539116499523595585849751911821424221026498706629560715780286639819553380957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2695582497617977929248759559107121105132493533147803578901433199097766904785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 539116499523595585849751911821424221026498706629560715780286639819553380957 + (1681081001891863066127904810184379169181522099919908964407120691053276775 : Int) * 5) * (2695582497617977929248759559107121105132493533147803578901433199097766904785 : Int) = (547521904533054901180391435872346116872406317129160260602322243274819764832 : Int) * 5 * 539116499523595585849751911821424221026498706629560715780286639819553380957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH3)) = N3.frac (547521904533054901180391435872346116872406317129160260602322243274819764832) (2695582497617977929248759559107121105132493533147803578901433199097766904785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2695582497617977929248759559107121105132493533147803578901433199097766904785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695582497617977929248759559107121105132493533147803578901433199097766904785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (547521904533054901180391435872346116872406317129160260602322243274819764832 : Int) * 2695582497617977929248759559107121105132493533147803578901433199097766904785 = (547521904533054901180391435872346116872406317129160260602322243274819764832 : Int) * 2695582497617977929248759559107121105132493533147803578901433199097766904785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH3)) = q11EdgeS001G015082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 2 3 q11EdgeS001G015082F04LogH3 q11EdgeS001G015082F04LogH2 q11EdgeS001G015082F04LogH3_exact hBridge32
theorem q11EdgeS001G015082F04LogH1_exact : hsum (q11EdgeS001G015082F04LogY ^ 2) 1 5 = q11EdgeS001G015082F04LogH1 := by
  have hBridge1 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt2 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge6 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge8 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogH1 = N3.frac (837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307) (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F04LogH2 = N3.frac (547521904533054901180391435872346116872406317129160260602322243274819764832) (2695582497617977929248759559107121105132493533147803578901433199097766904785) := rfl
  have hInt19 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2695582497617977929248759559107121105132493533147803578901433199097766904785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19739613840514383572761 : Int) * (547521904533054901180391435872346116872406317129160260602322243274819764832 : Int) * (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) = (10807870964705485538238907065654167424825313466022214172343770337031843498692414470302621980941152 : Int) * 919707644487005523373849 * 2695582497617977929248759559107121105132493533147803578901433199097766904785 := rfl
  have hBridge23 : ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH2) = N3.frac (10807870964705485538238907065654167424825313466022214172343770337031843498692414470302621980941152) (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 + (10807870964705485538238907065654167424825313466022214172343770337031843498692414470302621980941152 : Int) * 3) * (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) = (837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307 : Int) * 3 * 2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH2)) = N3.frac (837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307) (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307 : Int) * 2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 = (837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307 : Int) * 2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH2)) = q11EdgeS001G015082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 1 4 q11EdgeS001G015082F04LogH2 q11EdgeS001G015082F04LogH1 q11EdgeS001G015082F04LogH2_exact hBridge32
theorem q11EdgeS001G015082F04LogH0_exact : hsum (q11EdgeS001G015082F04LogY ^ 2) 0 6 = q11EdgeS001G015082F04LogH0 := by
  have hBridge1 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt2 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge6 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge8 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F04LogH0 = N3.frac (2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412) (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F04LogH1 = N3.frac (837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307) (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465) := rfl
  have hInt19 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19739613840514383572761 : Int) * (837190480766248705005974160671361391518163438285565030426892679964874372300651639865773017694930307 : Int) * (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) = (16525816801280333772796047086455251550268980744706634778045164726553913603063105994921645248152021009213639604071558567627 : Int) * 919707644487005523373849 * 2479147829404629658403205760817121672280014374458628448763646728883527586405877676186411187141967465 := rfl
  have hBridge23 : ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH1) = N3.frac (16525816801280333772796047086455251550268980744706634778045164726553913603063105994921645248152021009213639604071558567627) (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 + (16525816801280333772796047086455251550268980744706634778045164726553913603063105994921645248152021009213639604071558567627 : Int) * 1) * (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) = (2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412 : Int) * 1 * 2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH1)) = N3.frac (2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412) (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412 : Int) * 2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 = (2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412 : Int) * 2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F04LogY ^ 2) * q11EdgeS001G015082F04LogH1)) = q11EdgeS001G015082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 0 5 q11EdgeS001G015082F04LogH1 q11EdgeS001G015082F04LogH0 q11EdgeS001G015082F04LogH1_exact hBridge32
theorem q11EdgeS001G015082F04LogP0_exact : (q11EdgeS001G015082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F04LogP0 := by
  have hBridge1 : q11EdgeS001G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082F04LogP1_exact : (q11EdgeS001G015082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F04LogP1 := by
  have hBridge1 : q11EdgeS001G015082F04LogP1 = N3.frac (19739613840514383572761) (919707644487005523373849) := rfl
  have hBridge2 : q11EdgeS001G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt4 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge8 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge10 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19739613840514383572761 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 1 * 919707644487005523373849 := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogP0 * (q11EdgeS001G015082F04LogY ^ 2)) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19739613840514383572761 : Int) * 919707644487005523373849 = (19739613840514383572761 : Int) * 919707644487005523373849 := rfl
  have hBridge19 : (q11EdgeS001G015082F04LogP0 * (q11EdgeS001G015082F04LogY ^ 2)) = q11EdgeS001G015082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 0 q11EdgeS001G015082F04LogP0 q11EdgeS001G015082F04LogP1 q11EdgeS001G015082F04LogP0_exact hBridge19
theorem q11EdgeS001G015082F04LogP2_exact : (q11EdgeS001G015082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F04LogP2 := by
  have hBridge1 : q11EdgeS001G015082F04LogP2 = N3.frac (389652354572627011784147955684406370981163121) (845862151327836141271473569800148584675817074801) := rfl
  have hBridge2 : q11EdgeS001G015082F04LogP1 = N3.frac (19739613840514383572761) (919707644487005523373849) := rfl
  have hBridge3 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt4 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge8 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge10 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge9.trans hBridge8
  have hInt11 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845862151327836141271473569800148584675817074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19739613840514383572761 : Int) * (19739613840514383572761 : Int) * (845862151327836141271473569800148584675817074801 : Int) = (389652354572627011784147955684406370981163121 : Int) * 919707644487005523373849 * 919707644487005523373849 := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogP1 * (q11EdgeS001G015082F04LogY ^ 2)) = N3.frac (389652354572627011784147955684406370981163121) (845862151327836141271473569800148584675817074801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845862151327836141271473569800148584675817074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845862151327836141271473569800148584675817074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (389652354572627011784147955684406370981163121 : Int) * 845862151327836141271473569800148584675817074801 = (389652354572627011784147955684406370981163121 : Int) * 845862151327836141271473569800148584675817074801 := rfl
  have hBridge19 : (q11EdgeS001G015082F04LogP1 * (q11EdgeS001G015082F04LogY ^ 2)) = q11EdgeS001G015082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 1 q11EdgeS001G015082F04LogP1 q11EdgeS001G015082F04LogP2 q11EdgeS001G015082F04LogP1_exact hBridge19
theorem q11EdgeS001G015082F04LogP3_exact : (q11EdgeS001G015082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F04LogP3 := by
  have hBridge1 : q11EdgeS001G015082F04LogP3 = N3.frac (7691587011310846217252013936210599947193121170669875719211313347081) (777945886758435188816380825139140290081527715194171307042260663520279049) := rfl
  have hBridge2 : q11EdgeS001G015082F04LogP2 = N3.frac (389652354572627011784147955684406370981163121) (845862151327836141271473569800148584675817074801) := rfl
  have hBridge3 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt4 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge8 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge10 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge9.trans hBridge8
  have hInt11 : (845862151327836141271473569800148584675817074801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777945886758435188816380825139140290081527715194171307042260663520279049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389652354572627011784147955684406370981163121 : Int) * (19739613840514383572761 : Int) * (777945886758435188816380825139140290081527715194171307042260663520279049 : Int) = (7691587011310846217252013936210599947193121170669875719211313347081 : Int) * 845862151327836141271473569800148584675817074801 * 919707644487005523373849 := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogP2 * (q11EdgeS001G015082F04LogY ^ 2)) = N3.frac (7691587011310846217252013936210599947193121170669875719211313347081) (777945886758435188816380825139140290081527715194171307042260663520279049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777945886758435188816380825139140290081527715194171307042260663520279049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777945886758435188816380825139140290081527715194171307042260663520279049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7691587011310846217252013936210599947193121170669875719211313347081 : Int) * 777945886758435188816380825139140290081527715194171307042260663520279049 = (7691587011310846217252013936210599947193121170669875719211313347081 : Int) * 777945886758435188816380825139140290081527715194171307042260663520279049 := rfl
  have hBridge19 : (q11EdgeS001G015082F04LogP2 * (q11EdgeS001G015082F04LogY ^ 2)) = q11EdgeS001G015082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 2 q11EdgeS001G015082F04LogP2 q11EdgeS001G015082F04LogP3 q11EdgeS001G015082F04LogP2_exact hBridge19
theorem q11EdgeS001G015082F04LogP4_exact : (q11EdgeS001G015082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F04LogP4 := by
  have hBridge1 : q11EdgeS001G015082F04LogP4 = N3.frac (151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641) (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601) := rfl
  have hBridge2 : q11EdgeS001G015082F04LogP3 = N3.frac (7691587011310846217252013936210599947193121170669875719211313347081) (777945886758435188816380825139140290081527715194171307042260663520279049) := rfl
  have hBridge3 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt4 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge8 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge10 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge9.trans hBridge8
  have hInt11 : (777945886758435188816380825139140290081527715194171307042260663520279049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7691587011310846217252013936210599947193121170669875719211313347081 : Int) * (19739613840514383572761 : Int) * (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 : Int) = (151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641 : Int) * 777945886758435188816380825139140290081527715194171307042260663520279049 * 919707644487005523373849 := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogP3 * (q11EdgeS001G015082F04LogY ^ 2)) = N3.frac (151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641) (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641 : Int) * 715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 = (151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641 : Int) * 715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 := rfl
  have hBridge19 : (q11EdgeS001G015082F04LogP3 * (q11EdgeS001G015082F04LogY ^ 2)) = q11EdgeS001G015082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 3 q11EdgeS001G015082F04LogP3 q11EdgeS001G015082F04LogP4 q11EdgeS001G015082F04LogP3_exact hBridge19
theorem q11EdgeS001G015082F04LogP5_exact : (q11EdgeS001G015082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F04LogP5 := by
  have hBridge1 : q11EdgeS001G015082F04LogP5 = N3.frac (2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801) (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249) := rfl
  have hBridge2 : q11EdgeS001G015082F04LogP4 = N3.frac (151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641) (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601) := rfl
  have hBridge3 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt4 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge8 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge10 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge9.trans hBridge8
  have hInt11 : (715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151828957423992242539259676258275968796347174963908556419435552346740591005642610010460641 : Int) * (19739613840514383572761 : Int) * (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 : Int) = (2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801 : Int) * 715482779048955168370333552905374219994232142700902871216059662015448076884813182160580429189601 * 919707644487005523373849 := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogP4 * (q11EdgeS001G015082F04LogY ^ 2)) = N3.frac (2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801) (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801 : Int) * 658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 = (2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801 : Int) * 658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 := rfl
  have hBridge19 : (q11EdgeS001G015082F04LogP4 * (q11EdgeS001G015082F04LogY ^ 2)) = q11EdgeS001G015082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 4 q11EdgeS001G015082F04LogP4 q11EdgeS001G015082F04LogP5 q11EdgeS001G015082F04LogP4_exact hBridge19
theorem q11EdgeS001G015082F04LogP6_exact : (q11EdgeS001G015082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F04LogP6 := by
  have hBridge1 : q11EdgeS001G015082F04LogP6 = N3.frac (59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561) (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401) := rfl
  have hBridge2 : q11EdgeS001G015082F04LogP5 = N3.frac (2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801) (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249) := rfl
  have hBridge3 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hInt4 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge8 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge10 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge9.trans hBridge8
  have hInt11 : (658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2997044989357506340448937933639076567273455037386244453455575328571692250179862245750954521506749168100950199801 : Int) * (19739613840514383572761 : Int) * (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 : Int) = (59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561 : Int) * 658034981390131183839215167277171269166443707491648504769045174401032661596351604492496158833195030248640934038426144249 * 919707644487005523373849 := rfl
  have hBridge15 : (q11EdgeS001G015082F04LogP5 * (q11EdgeS001G015082F04LogY ^ 2)) = N3.frac (59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561) (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561 : Int) * 605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 = (59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561 : Int) * 605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 := rfl
  have hBridge19 : (q11EdgeS001G015082F04LogP5 * (q11EdgeS001G015082F04LogY ^ 2)) = q11EdgeS001G015082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04LogY ^ 2) 5 q11EdgeS001G015082F04LogP5 q11EdgeS001G015082F04LogP6 q11EdgeS001G015082F04LogP5_exact hBridge19
def q11EdgeS001G015082F04LogPositive : QI := ⟨((4248243365321 : Rat) / 1099511627776), ((4248243365387 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082F04LogPositive_exact : logPos q11EdgeS001G015082F04LogArgument q11EdgeS001G015082F04LogK = q11EdgeS001G015082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082F04LogArgument q11EdgeS001G015082F04LogK q11EdgeS001G015082F04LogDown q11EdgeS001G015082F04LogUp q11EdgeS001G015082F04LogY q11EdgeS001G015082F04LogH0 q11EdgeS001G015082F04LogP6 q11EdgeS001G015082F04LogPositive
    q11EdgeS001G015082F04LogDown_exact q11EdgeS001G015082F04LogUp_exact q11EdgeS001G015082F04LogY_exact q11EdgeS001G015082F04LogH0_exact q11EdgeS001G015082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F04LogDown = N3.frac (409258077819) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082F04LogUp = N3.frac (818516155639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082F04LogY = N3.frac (-140497736069) (959013891707) := rfl
  have hBridge7 : q11EdgeS001G015082F04LogH0 = N3.frac (2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412) (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785) := rfl
  have hBridge8 : q11EdgeS001G015082F04LogP6 = N3.frac (59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561) (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409258077819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409258077818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959013891707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959013891706 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140497736069 : Int) * 1 < (0 : Int) * 959013891707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140497736068 rfl
  have hBridge16 : q11EdgeS001G015082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082F04LogY) = N3.frac (140497736069) (959013891707) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140497736069) (959013891707))
  have hInt18 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140497736069 : Int) * (2296617027318084885775676601701853699211996427203268703802786694026132086034421415561420835605172800820754476047218148390412 : Int) * (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 : Int) = (-322669492955707653192249023525805877259938387307775818160971661563988564812596540892669874019493006060851868953132437794222982346170428 : Int) * 959013891707 * 2280091210516804552002880554615398447661727446458562069024741529299578172431358309566499190357020779811540836443146589822785 := rfl
  have hBridge22 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0) = N3.frac (-322669492955707653192249023525805877259938387307775818160971661563988564812596540892669874019493006060851868953132437794222982346170428) (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-322669492955707653192249023525805877259938387307775818160971661563988564812596540892669874019493006060851868953132437794222982346170428 : Int) * (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 : Int) = (-645338985911415306384498047051611754519876774615551636321943323127977129625193081785339748038986012121703737906264875588445964692340856 : Int) * 1 * 2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) = N3.frac (-645338985911415306384498047051611754519876774615551636321943323127977129625193081785339748038986012121703737906264875588445964692340856) (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (580395018071004880448390770298908784128899344089307148452376697566890194369380388693934609595453900777641980319798029145830837049439551623640037910713782507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140497736069 : Int) * (59160510752565715575164774381476752475163993051562183809662139830120922383776624818294316052769396510252671931205016183132575171220561 : Int) * (580395018071004880448390770298908784128899344089307148452376697566890194369380388693934609595453900777641980319798029145830837049439551623640037910713782507 : Int) = (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709 : Int) * 959013891707 * 605199802724368066449897280287498366346017817048150089620896413277205001593033705668878345462419282658452699597311641579268330382189262828344401 := rfl
  have hBridge32 : ((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) = N3.frac (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709) (580395018071004880448390770298908784128899344089307148452376697566890194369380388693934609595453900777641980319798029145830837049439551623640037910713782507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959013891707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140497736069 : Int) * (-140497736069 : Int) * (919707644487005523373849 : Int) = (19739613840514383572761 : Int) * 959013891707 * 959013891707 := rfl
  have hBridge37 : (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) = N3.frac (19739613840514383572761) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082F04LogY ^ 2) = (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogY) := pow_two q11EdgeS001G015082F04LogY
  have hBridge39 : (q11EdgeS001G015082F04LogY ^ 2) = N3.frac (19739613840514383572761) (919707644487005523373849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919707644487005523373849 - (19739613840514383572761 : Int) * 1) * (919707644487005523373849 : Int) = (899968030646491139801088 : Int) * 1 * 919707644487005523373849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2)) = N3.frac (899968030646491139801088) (919707644487005523373849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (580395018071004880448390770298908784128899344089307148452376697566890194369380388693934609595453900777641980319798029145830837049439551623640037910713782507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919707644487005523373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (567938044813953872483613561230536227322422819032345941485141534374908052089507286524721882742696011028228264588340087297848292724491312945356211285376630784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (899968030646491139801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709 : Int) * 919707644487005523373849 * (567938044813953872483613561230536227322422819032345941485141534374908052089507286524721882742696011028228264588340087297848292724491312945356211285376630784 : Int) = (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709 : Int) * 580395018071004880448390770298908784128899344089307148452376697566890194369380388693934609595453900777641980319798029145830837049439551623640037910713782507 * (899968030646491139801088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))) = N3.frac (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709) (567938044813953872483613561230536227322422819032345941485141534374908052089507286524721882742696011028228264588340087297848292724491312945356211285376630784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (567938044813953872483613561230536227322422819032345941485141534374908052089507286524721882742696011028228264588340087297848292724491312945356211285376630784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709 : Int) * (283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 : Int) = (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709 : Int) * 1 * 567938044813953872483613561230536227322422819032345941485141534374908052089507286524721882742696011028228264588340087297848292724491312945356211285376630784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2)))) = N3.frac (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709) (283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G015082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G015082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G015082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818516155639 : Int) * 549755813888 - (409258077819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G015082F04LogUp - q11EdgeS001G015082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818516155638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409258077819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818516155638 : Int) = (1 : Int) * 1099511627776 * (409258077819 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082F04LogUp - q11EdgeS001G015082F04LogDown) / q11EdgeS001G015082F04LogDown) = N3.frac (1) (818516155638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-645338985911415306384498047051611754519876774615551636321943323127977129625193081785339748038986012121703737906264875588445964692340856 : Int) * 283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 - (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709 : Int) * 2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995) * (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) = (-96797409384616952481470216383906607631366681978820149793372547716672500928964715355970397904629685340587179336571130327560299731984295947051679360400708430783 : Int) * 2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 * 283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) = N3.frac (-96797409384616952481470216383906607631366681978820149793372547716672500928964715355970397904629685340587179336571130327560299731984295947051679360400708430783) (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-96797409384616952481470216383906607631366681978820149793372547716672500928964715355970397904629685340587179336571130327560299731984295947051679360400708430783 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760) * (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 : Int) = (120854436725841506219450120510714935742092107643127593715525943665851247747920856016308312986890560261351214240381407536301830387963070339429008385418786392929533440917681777 : Int) * 327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) + ((q11EdgeS001G015082F04LogK : Rat) * L2.lo)) = N3.frac (120854436725841506219450120510714935742092107643127593715525943665851247747920856016308312986890560261351214240381407536301830387963070339429008385418786392929533440917681777) (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-645338985911415306384498047051611754519876774615551636321943323127977129625193081785339748038986012121703737906264875588445964692340856 : Int) * 283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 + (8311917825421214471457623002234653491714833173250533609031176253914101849430682561172349899544864547417889553492486888826634316042448863964114709 : Int) * 2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995) * (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) = (-96797409365416422304747210954839498496204632412958885163163815079810483782423140083785521188321557072638542232035805458992655018794770676993622484643603452993 : Int) * 2186639145244645340138175142155987825920519792706561084726631332083371229016867630781521236656151104797333715589495982754634682311143995 * 283969022406976936241806780615268113661211409516172970742570767187454026044753643262360941371348005514114132294170043648924146362245656472678105642688315392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) = N3.frac (-96797409365416422304747210954839498496204632412958885163163815079810483782423140083785521188321557072638542232035805458992655018794770676993622484643603452993) (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818516155638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-96797409365416422304747210954839498496204632412958885163163815079810483782423140083785521188321557072638542232035805458992655018794770676993622484643603452993 : Int) * 818516155638 + (1 : Int) * 327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760) * (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) = (-96797409365015716443756100740225642139652947350861700156017345567979991337770468298225850886174671242982322695296015932957239526227110476334264056702407185473 : Int) * 327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 * 818516155638 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) + ((q11EdgeS001G015082F04LogUp - q11EdgeS001G015082F04LogDown) / q11EdgeS001G015082F04LogDown)) = N3.frac (-96797409365015716443756100740225642139652947350861700156017345567979991337770468298225850886174671242982322695296015932957239526227110476334264056702407185473) (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-96797409365015716443756100740225642139652947350861700156017345567979991337770468298225850886174671242982322695296015932957239526227110476334264056702407185473 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760) * (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 : Int) = (120854436727710825757536250745334201838194770265352616762498923899676892076843152776328912678180953789852059001750975032870116439003317672307546482608562207430881866983491983 : Int) * 327984220880058361359286831610634671278699177991179781207669236101509400081690457968026887283906946368801822799766400414507389048393733225943212017305004277760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) + ((q11EdgeS001G015082F04LogUp - q11EdgeS001G015082F04LogDown) / q11EdgeS001G015082F04LogDown)) + ((q11EdgeS001G015082F04LogK : Rat) * L2.hi)) = N3.frac (120854436727710825757536250745334201838194770265352616762498923899676892076843152776328912678180953789852059001750975032870116439003317672307546482608562207430881866983491983) (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248243365321 : Int) * 31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 ≤ (120854436725841506219450120510714935742092107643127593715525943665851247747920856016308312986890560261351214240381407536301830387963070339429008385418786392929533440917681777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1565497806459755845071774700894720385432271789039264320618762876571660682474319512352694506652338460571311125476034865132569761095443363403432060757954887626613849642237952 rfl
  have hInt115 : (120854436725841506219450120510714935742092107643127593715525943665851247747920856016308312986890560261351214240381407536301830387963070339429008385418786392929533440917681777 : Int) * 1099511627776 < ((4248243365321 : Int)+1) * 31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29713514957522860709120466167734226994509590125707952972898277004324850403197149028604459508307659323928984780568581873616685328511197759981349969090621112373386150357762047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) + ((q11EdgeS001G015082F04LogK : Rat) * L2.lo))) = N3.frac (4248243365321) 1099511627776 := root129_rdn_cert (4248243365321 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248243365387 : Int)-1) * 31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 < (120854436727710825757536250745334201838194770265352616762498923899676892076843152776328912678180953789852059001750975032870116439003317672307546482608562207430881866983491983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23768236302151161777534171176340570059598892666846946625518462483676106544609270212521361967832555032587518493473436764088351999587717279752697107494348578181181148976119807 rfl
  have hInt119 : (120854436727710825757536250745334201838194770265352616762498923899676892076843152776328912678180953789852059001750975032870116439003317672307546482608562207430881866983491983 : Int) * 1099511627776 ≤ (4248243365387 : Int) * 31279012763982616554192240868628947379941861914747217293517039880896511085671468540957154014959997784500295906044616738749255089606641123384782029848576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7510776461831454776658069692288377320342969247900270667998577397220404541062198328435792047127442751912777412571179974660903090018923843632084922354227421818818851023880192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) + ((q11EdgeS001G015082F04LogUp - q11EdgeS001G015082F04LogDown) / q11EdgeS001G015082F04LogDown)) + ((q11EdgeS001G015082F04LogK : Rat) * L2.hi))) = N3.frac (4248243365387) 1099511627776 := root129_rup_cert (4248243365387 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082F04LogPositive.lo = N3.frac (4248243365321) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G015082F04LogPositive.hi = N3.frac (4248243365387) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248243365321 : Int) * 1099511627776 = (4248243365321 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) + ((q11EdgeS001G015082F04LogK : Rat) * L2.lo))) = q11EdgeS001G015082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248243365387 : Int) * 1099511627776 = (4248243365387 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082F04LogY * q11EdgeS001G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082F04LogY) * q11EdgeS001G015082F04LogP6) / ((1 : Rat) - (q11EdgeS001G015082F04LogY ^ 2))))) + ((q11EdgeS001G015082F04LogUp - q11EdgeS001G015082F04LogDown) / q11EdgeS001G015082F04LogDown)) + ((q11EdgeS001G015082F04LogK : Rat) * L2.hi))) = q11EdgeS001G015082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082F04LogValue : QI := ⟨((4248243365321 : Rat) / 1099511627776), ((4248243365387 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082F04LogValue_exact : logI q11EdgeS001G015082F04LogArgument = q11EdgeS001G015082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082F04LogArgument q11EdgeS001G015082F04LogK q11EdgeS001G015082F04LogPositive q11EdgeS001G015082F04LogValue q11EdgeS001G015082F04LogK_exact q11EdgeS001G015082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F04LogArgument = N3.frac (1195423525375621906121811884079032588349279481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (1195423525375621906121811884079032588349279481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195423525375621906121811884079032588349279480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F04LogPositive.lo = N3.frac (4248243365321) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082F04LogPositive.hi = N3.frac (4248243365387) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G015082F04LogValue.lo = N3.frac (4248243365321) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082F04LogValue.hi = N3.frac (4248243365387) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248243365321 : Int) * 1099511627776 = (4248243365321 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082F04LogPositive.lo = q11EdgeS001G015082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248243365387 : Int) * 1099511627776 = (4248243365387 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G015082F04LogPositive.hi = q11EdgeS001G015082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082F04AtanMagnitude : Rat := ((34571457536551755717941 : Rat) / 487697830650000000000)
def q11EdgeS001G015082F04AtanReduced : Rat := ((487697830650000000000 : Rat) / 34571457536551755717941)
def q11EdgeS001G015082F04AtanRatio : Rat := ((487697830650000000000 : Rat) / 34571457536551755717941)
def q11EdgeS001G015082F04AtanDown : Rat := ((3877688951 : Rat) / 274877906944)
def q11EdgeS001G015082F04AtanUp : Rat := ((15510755805 : Rat) / 1099511627776)
def q11EdgeS001G015082F04AtanIndex : Nat := 0
theorem q11EdgeS001G015082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082F04AtanArgument = q11EdgeS001G015082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082F04AtanArgument = N3.frac (34571457536551755717941) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (34571457536551755717941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34571457536551755717941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082F04AtanMagnitude = N3.frac (34571457536551755717941) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34571457536551755717941 : Int) * 487697830650000000000 = (34571457536551755717941 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082F04AtanArgument = q11EdgeS001G015082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082F04AtanMagnitude = q11EdgeS001G015082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G015082F04AtanMagnitude = N3.frac (34571457536551755717941) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (34571457536551755717941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34083759705901755717940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (34571457536551755717941 : Int) = (487697830650000000000 : Int) * 1 * (34571457536551755717941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082F04AtanMagnitude) = N3.frac (487697830650000000000) (34571457536551755717941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082F04AtanReduced = N3.frac (487697830650000000000) (34571457536551755717941) := rfl
  have hInt14 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 34571457536551755717941 = (487697830650000000000 : Int) * 34571457536551755717941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082F04AtanMagnitude) = q11EdgeS001G015082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082F04AtanIndex_exact : atIdx q11EdgeS001G015082F04AtanReduced = q11EdgeS001G015082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G015082F04AtanReduced = N3.frac (487697830650000000000) (34571457536551755717941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34571457536551755717941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34571457536551755717940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (487697830650000000000 : Int) * 8 < (1 : Int) * 34571457536551755717941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30669874891351755717940 rfl
  have hBridge13 : q11EdgeS001G015082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082F04AtanIndex]
theorem q11EdgeS001G015082F04AtanRatio_exact : (q11EdgeS001G015082F04AtanReduced - (q11EdgeS001G015082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082F04AtanReduced * ((q11EdgeS001G015082F04AtanIndex : Rat) / 4)) = q11EdgeS001G015082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G015082F04AtanReduced = N3.frac (487697830650000000000) (34571457536551755717941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 1 - (0 : Int) * 34571457536551755717941) * (34571457536551755717941 : Int) = (487697830650000000000 : Int) * 34571457536551755717941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082F04AtanReduced - ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (487697830650000000000) (34571457536551755717941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34571457536551755717941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082F04AtanReduced * ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082F04AtanReduced * ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (487697830650000000000 : Int) * 1 * (34571457536551755717941 : Int) = (487697830650000000000 : Int) * 34571457536551755717941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F04AtanReduced - ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F04AtanReduced * ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (487697830650000000000) (34571457536551755717941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082F04AtanRatio = N3.frac (487697830650000000000) (34571457536551755717941) := rfl
  have hInt35 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34571457536551755717941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (487697830650000000000 : Int) * 34571457536551755717941 = (487697830650000000000 : Int) * 34571457536551755717941 := rfl
  have hBridge38 : ((q11EdgeS001G015082F04AtanReduced - ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F04AtanReduced * ((q11EdgeS001G015082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082F04AtanDown_exact : rdn q11EdgeS001G015082F04AtanRatio = q11EdgeS001G015082F04AtanDown := by
  have hBridge1 : q11EdgeS001G015082F04AtanRatio = N3.frac (487697830650000000000) (34571457536551755717941) := rfl
  have hInt2 : 0 < (34571457536551755717941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15510755804 : Int) * 34571457536551755717941 ≤ (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2995796985956447320436 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 < ((15510755804 : Int)+1) * 34571457536551755717941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31575660550595308397504 rfl
  have hBridge5 : (rdn q11EdgeS001G015082F04AtanRatio) = N3.frac (15510755804) 1099511627776 := root129_rdn_cert (15510755804 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15510755804 : Int) * 274877906944 = (3877688951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082F04AtanRatio) = q11EdgeS001G015082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082F04AtanUp_exact : rup q11EdgeS001G015082F04AtanRatio = q11EdgeS001G015082F04AtanUp := by
  have hBridge1 : q11EdgeS001G015082F04AtanRatio = N3.frac (487697830650000000000) (34571457536551755717941) := rfl
  have hInt2 : 0 < (34571457536551755717941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15510755805 : Int)-1) * 34571457536551755717941 < (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2995796985956447320435 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 ≤ (15510755805 : Int) * 34571457536551755717941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31575660550595308397505 rfl
  have hBridge5 : (rup q11EdgeS001G015082F04AtanRatio) = N3.frac (15510755805) 1099511627776 := root129_rup_cert (15510755805 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F04AtanUp = N3.frac (15510755805) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15510755805 : Int) * 1099511627776 = (15510755805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082F04AtanRatio) = q11EdgeS001G015082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082F04AtanH0 : Rat := ((8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G015082F04AtanH1 : Rat := ((37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G015082F04AtanH2 : Rat := ((298889402897953431838818312949937935547196262383478360832760577762460533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G015082F04AtanH3 : Rat := ((565102619032821627009263004913192972548729051295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G015082F04AtanH4 : Rat := ((831001172740651190286887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G015082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F04AtanP1 : Rat := ((15036471600707480401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G015082F04AtanP2 : Rat := ((226095478198882577914886751717799120801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G015082F04AtanP3 : Rat := ((3399678236985875154132414063396075517404101712421738921201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G015082F04AtanP4 : Rat := ((51119165261981387078631406689077226177571576051220180869802392924688590881601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G015082F04AtanP5 : Rat := ((768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G015082F04AtanP6 : Rat := ((11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G015082F04AtanH6_exact : hsum (-q11EdgeS001G015082F04AtanDown ^ 2) 6 0 = q11EdgeS001G015082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge8 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (-15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082F04AtanH5_exact : hsum (-q11EdgeS001G015082F04AtanDown ^ 2) 5 1 = q11EdgeS001G015082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge8 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (-15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15036471600707480401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH6)) = q11EdgeS001G015082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F04AtanDown ^ 2) 5 0 q11EdgeS001G015082F04AtanH6 q11EdgeS001G015082F04AtanH5 q11EdgeS001G015082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_840e3dfaa3370111 : q11EdgeS001G015082F04AtanH4 = N3.frac (831001172740651190286887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanH4_exact : hsum (-q11EdgeS001G015082F04AtanDown ^ 2) 4 2 = q11EdgeS001G015082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge8 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (-15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F04AtanH4 = N3.frac (831001172740651190286887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_840e3dfaa3370111
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15036471600707480401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-15036471600707480401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH5) = N3.frac (-15036471600707480401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-15036471600707480401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831001172740651190286887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH5)) = N3.frac (831001172740651190286887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831001172740651190286887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831001172740651190286887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH5)) = q11EdgeS001G015082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F04AtanDown ^ 2) 4 1 q11EdgeS001G015082F04AtanH5 q11EdgeS001G015082F04AtanH4 q11EdgeS001G015082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d412c47fdaaabb47 : q11EdgeS001G015082F04AtanH3 = N3.frac (565102619032821627009263004913192972548729051295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanH3_exact : hsum (-q11EdgeS001G015082F04AtanDown ^ 2) 3 3 = q11EdgeS001G015082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge8 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (-15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F04AtanH3 = N3.frac (565102619032821627009263004913192972548729051295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d412c47fdaaabb47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F04AtanH4 = N3.frac (831001172740651190286887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_840e3dfaa3370111
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15036471600707480401 : Int) * (831001172740651190286887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-12495325534069412831176998401014494119801687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH4) = N3.frac (-12495325534069412831176998401014494119801687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-12495325534069412831176998401014494119801687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565102619032821627009263004913192972548729051295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH4)) = N3.frac (565102619032821627009263004913192972548729051295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565102619032821627009263004913192972548729051295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565102619032821627009263004913192972548729051295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH4)) = q11EdgeS001G015082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F04AtanDown ^ 2) 3 2 q11EdgeS001G015082F04AtanH4 q11EdgeS001G015082F04AtanH3 q11EdgeS001G015082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40503aa1757ffd16 : q11EdgeS001G015082F04AtanH2 = N3.frac (298889402897953431838818312949937935547196262383478360832760577762460533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanH2_exact : hsum (-q11EdgeS001G015082F04AtanDown ^ 2) 2 4 = q11EdgeS001G015082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge8 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (-15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F04AtanH2 = N3.frac (298889402897953431838818312949937935547196262383478360832760577762460533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40503aa1757ffd16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F04AtanH3 = N3.frac (565102619032821627009263004913192972548729051295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d412c47fdaaabb47
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15036471600707480401 : Int) * (565102619032821627009263004913192972548729051295 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-8497149482572440889910066987145872418478994730301367543250536169295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH3) = N3.frac (-8497149482572440889910066987145872418478994730301367543250536169295) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-8497149482572440889910066987145872418478994730301367543250536169295 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298889402897953431838818312949937935547196262383478360832760577762460533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH3)) = N3.frac (298889402897953431838818312949937935547196262383478360832760577762460533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298889402897953431838818312949937935547196262383478360832760577762460533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298889402897953431838818312949937935547196262383478360832760577762460533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH3)) = q11EdgeS001G015082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F04AtanDown ^ 2) 2 3 q11EdgeS001G015082F04AtanH3 q11EdgeS001G015082F04AtanH2 q11EdgeS001G015082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_32298c0096b5260f : q11EdgeS001G015082F04AtanH1 = N3.frac (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanH1_exact : hsum (-q11EdgeS001G015082F04AtanDown ^ 2) 1 5 = q11EdgeS001G015082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge8 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (-15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F04AtanH1 = N3.frac (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_32298c0096b5260f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F04AtanH2 = N3.frac (298889402897953431838818312949937935547196262383478360832760577762460533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40503aa1757ffd16
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15036471600707480401 : Int) * (298889402897953431838818312949937935547196262383478360832760577762460533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-4494242018427492870583821996268307337030012642521363248013121263621613498067740060633513733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH2) = N3.frac (-4494242018427492870583821996268307337030012642521363248013121263621613498067740060633513733) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-4494242018427492870583821996268307337030012642521363248013121263621613498067740060633513733 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH2)) = N3.frac (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH2)) = q11EdgeS001G015082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F04AtanDown ^ 2) 1 4 q11EdgeS001G015082F04AtanH2 q11EdgeS001G015082F04AtanH1 q11EdgeS001G015082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_64ef3b778a81884d : q11EdgeS001G015082F04AtanH0 = N3.frac (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanH0_exact : hsum (-q11EdgeS001G015082F04AtanDown ^ 2) 0 6 = q11EdgeS001G015082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge8 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (-15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F04AtanH0 = N3.frac (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_64ef3b778a81884d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F04AtanH1 = N3.frac (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_32298c0096b5260f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15036471600707480401 : Int) * (37639930600642875381370292499809040108894105902303980548507862382805344806128394590208549994747 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-565971747529167050609268564589676519487899322927051663794889382078115437935797052057647483935360390309112155453547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH1) = N3.frac (-565971747529167050609268564589676519487899322927051663794889382078115437935797052057647483935360390309112155453547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-565971747529167050609268564589676519487899322927051663794889382078115437935797052057647483935360390309112155453547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH1)) = N3.frac (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F04AtanDown ^ 2)) * q11EdgeS001G015082F04AtanH1)) = q11EdgeS001G015082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F04AtanDown ^ 2) 0 5 q11EdgeS001G015082F04AtanH1 q11EdgeS001G015082F04AtanH0 q11EdgeS001G015082F04AtanH1_exact hBridge33
theorem q11EdgeS001G015082F04AtanP0_exact : (q11EdgeS001G015082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9cb417e07fbd6cc8 : q11EdgeS001G015082F04AtanP1 = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanP1_exact : (q11EdgeS001G015082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G015082F04AtanP1 = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9cb417e07fbd6cc8
  have hBridge2 : q11EdgeS001G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge10 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15036471600707480401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04AtanP0 * (q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15036471600707480401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (15036471600707480401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F04AtanP0 * (q11EdgeS001G015082F04AtanDown ^ 2)) = q11EdgeS001G015082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04AtanDown ^ 2) 0 q11EdgeS001G015082F04AtanP0 q11EdgeS001G015082F04AtanP1 q11EdgeS001G015082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8cc7b1f82daa9aad : q11EdgeS001G015082F04AtanP2 = N3.frac (226095478198882577914886751717799120801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanP2_exact : (q11EdgeS001G015082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G015082F04AtanP2 = N3.frac (226095478198882577914886751717799120801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8cc7b1f82daa9aad
  have hBridge2 : q11EdgeS001G015082F04AtanP1 = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9cb417e07fbd6cc8
  have hBridge3 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge10 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15036471600707480401 : Int) * (15036471600707480401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (226095478198882577914886751717799120801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04AtanP1 * (q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (226095478198882577914886751717799120801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226095478198882577914886751717799120801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (226095478198882577914886751717799120801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F04AtanP1 * (q11EdgeS001G015082F04AtanDown ^ 2)) = q11EdgeS001G015082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04AtanDown ^ 2) 1 q11EdgeS001G015082F04AtanP1 q11EdgeS001G015082F04AtanP2 q11EdgeS001G015082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_972d20ad95612fff : q11EdgeS001G015082F04AtanP3 = N3.frac (3399678236985875154132414063396075517404101712421738921201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanP3_exact : (q11EdgeS001G015082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G015082F04AtanP3 = N3.frac (3399678236985875154132414063396075517404101712421738921201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_972d20ad95612fff
  have hBridge2 : q11EdgeS001G015082F04AtanP2 = N3.frac (226095478198882577914886751717799120801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8cc7b1f82daa9aad
  have hBridge3 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge10 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226095478198882577914886751717799120801 : Int) * (15036471600707480401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3399678236985875154132414063396075517404101712421738921201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04AtanP2 * (q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (3399678236985875154132414063396075517404101712421738921201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3399678236985875154132414063396075517404101712421738921201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3399678236985875154132414063396075517404101712421738921201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F04AtanP2 * (q11EdgeS001G015082F04AtanDown ^ 2)) = q11EdgeS001G015082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04AtanDown ^ 2) 2 q11EdgeS001G015082F04AtanP2 q11EdgeS001G015082F04AtanP3 q11EdgeS001G015082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bcd5739343bb4a32 : q11EdgeS001G015082F04AtanP4 = N3.frac (51119165261981387078631406689077226177571576051220180869802392924688590881601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanP4_exact : (q11EdgeS001G015082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G015082F04AtanP4 = N3.frac (51119165261981387078631406689077226177571576051220180869802392924688590881601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bcd5739343bb4a32
  have hBridge2 : q11EdgeS001G015082F04AtanP3 = N3.frac (3399678236985875154132414063396075517404101712421738921201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_972d20ad95612fff
  have hBridge3 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge10 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3399678236985875154132414063396075517404101712421738921201 : Int) * (15036471600707480401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (51119165261981387078631406689077226177571576051220180869802392924688590881601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04AtanP3 * (q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (51119165261981387078631406689077226177571576051220180869802392924688590881601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51119165261981387078631406689077226177571576051220180869802392924688590881601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (51119165261981387078631406689077226177571576051220180869802392924688590881601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F04AtanP3 * (q11EdgeS001G015082F04AtanDown ^ 2)) = q11EdgeS001G015082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04AtanDown ^ 2) 3 q11EdgeS001G015082F04AtanP3 q11EdgeS001G015082F04AtanP4 q11EdgeS001G015082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b88bf8aabe6e311c : q11EdgeS001G015082F04AtanP5 = N3.frac (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanP5_exact : (q11EdgeS001G015082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G015082F04AtanP5 = N3.frac (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b88bf8aabe6e311c
  have hBridge2 : q11EdgeS001G015082F04AtanP4 = N3.frac (51119165261981387078631406689077226177571576051220180869802392924688590881601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bcd5739343bb4a32
  have hBridge3 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge10 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51119165261981387078631406689077226177571576051220180869802392924688590881601 : Int) * (15036471600707480401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04AtanP4 * (q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F04AtanP4 * (q11EdgeS001G015082F04AtanDown ^ 2)) = q11EdgeS001G015082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04AtanDown ^ 2) 4 q11EdgeS001G015082F04AtanP4 q11EdgeS001G015082F04AtanP5 q11EdgeS001G015082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb40e80b754c9bbf : q11EdgeS001G015082F04AtanP6 = N3.frac (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanP6_exact : (q11EdgeS001G015082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G015082F04AtanP6 = N3.frac (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cb40e80b754c9bbf
  have hBridge2 : q11EdgeS001G015082F04AtanP5 = N3.frac (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b88bf8aabe6e311c
  have hBridge3 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3877688951 : Int) * (3877688951 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15036471600707480401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F04AtanDown ^ 2) = (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanDown) := pow_two q11EdgeS001G015082F04AtanDown
  have hBridge10 : (q11EdgeS001G015082F04AtanDown ^ 2) = N3.frac (15036471600707480401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (768651876713655494074779975333286107761413998557488430826566228925181261372330646108640019002001 : Int) * (15036471600707480401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F04AtanP5 * (q11EdgeS001G015082F04AtanDown ^ 2)) = N3.frac (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F04AtanP5 * (q11EdgeS001G015082F04AtanDown ^ 2)) = q11EdgeS001G015082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F04AtanDown ^ 2) 5 q11EdgeS001G015082F04AtanP5 q11EdgeS001G015082F04AtanP6 q11EdgeS001G015082F04AtanP5_exact hBridge19
def q11EdgeS001G015082F04AtanSeries : QI := ⟨((32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Rat) / (45045 * 2 ^ 494)), ((32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G015082F04AtanShifted : QI := ⟨((32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Rat) / (45045 * 2 ^ 494)), ((32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G015082F04AtanPositive : QI := ⟨((68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813 : Rat) / (859165191650390625 * 2 ^ 494)), ((68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G015082F04AtanValue : QI := ⟨((855799549581 : Rat) / 549755813888), ((427899774791 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_efda671e0e0ac784 : q11EdgeS001G015082F04AtanSeries.lo = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e16d11d8a25bf04 : q11EdgeS001G015082F04AtanSeries.hi = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanSeries_exact : atser q11EdgeS001G015082F04AtanRatio = q11EdgeS001G015082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082F04AtanRatio q11EdgeS001G015082F04AtanDown q11EdgeS001G015082F04AtanUp q11EdgeS001G015082F04AtanH0 q11EdgeS001G015082F04AtanP6 q11EdgeS001G015082F04AtanSeries
    q11EdgeS001G015082F04AtanDown_exact q11EdgeS001G015082F04AtanUp_exact q11EdgeS001G015082F04AtanH0_exact q11EdgeS001G015082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F04AtanDown = N3.frac (3877688951) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G015082F04AtanUp = N3.frac (15510755805) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082F04AtanH0 = N3.frac (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_64ef3b778a81884d
  have hBridge7 : q11EdgeS001G015082F04AtanP6 = N3.frac (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cb40e80b754c9bbf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3877688951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3877688951 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3877688951 : Int) * (8532430995159150237358570353122761688143093136437246242363757400974886005701928875982344388339579183071876261995366293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (33086113395098571361954355683460301344718579962126645258880210196604792092794892601784586105741239434187420819978613087563928643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanH0) = N3.frac (33086113395098571361954355683460301344718579962126645258880210196604792092794892601784586105741239434187420819978613087563928643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3877688951 : Int) * (11557812115035388306806176926471535554964604529318890145478692963346626398570271823815598456160578109879783287282401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (44817600336206666211296910366329812837489900179424415872705510309890661168860865248276364794906531618453299591369425174451351 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanP6) = N3.frac (44817600336206666211296910366329812837489900179424415872705510309890661168860865248276364794906531618453299591369425174451351) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44817600336206666211296910366329812837489900179424415872705510309890661168860865248276364794906531618453299591369425174451351 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (44817600336206666211296910366329812837489900179424415872705510309890661168860865248276364794906531618453299591369425174451351 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanP6) / (13 : Rat)) = N3.frac (44817600336206666211296910366329812837489900179424415872705510309890661168860865248276364794906531618453299591369425174451351) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33086113395098571361954355683460301344718579962126645258880210196604792092794892601784586105741239434187420819978613087563928643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (44817600336206666211296910366329812837489900179424415872705510309890661168860865248276364794906531618453299591369425174451351 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanH0) - ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanP6) / (13 : Rat))) = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33086113395098571361954355683460301344718579962126645258880210196604792092794892601784586105741239434187420819978613087563928643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (44817600336206666211296910366329812837489900179424415872705510309890661168860865248276364794906531618453299591369425174451351 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (32498908612651082501042971581607452850273972275134780618292846660077919437279480404857165966843855941176236587760128613734130042253537329305259775193039 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanH0) + ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanP6) / (13 : Rat))) = N3.frac (32498908612651082501042971581607452850273972275134780618292846660077919437279480404857165966843855941176236587760128613734130042253537329305259775193039) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15510755805 : Int) * 274877906944 - (3877688951 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G015082F04AtanUp - q11EdgeS001G015082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((32498908612651082501042971581607452850273972275134780618292846660077919437279480404857165966843855941176236587760128613734130042253537329305259775193039 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanH0) + ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F04AtanUp - q11EdgeS001G015082F04AtanDown)) = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082F04AtanSeries.lo = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efda671e0e0ac784
  have hBridge52 : q11EdgeS001G015082F04AtanSeries.hi = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e16d11d8a25bf04
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanH0) - ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanP6) / (13 : Rat))) = q11EdgeS001G015082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanH0) + ((q11EdgeS001G015082F04AtanDown * q11EdgeS001G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F04AtanUp - q11EdgeS001G015082F04AtanDown)) = q11EdgeS001G015082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f323804a87e7cbb3 : q11EdgeS001G015082F04AtanShifted.lo = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_245aaae538361bfa : q11EdgeS001G015082F04AtanShifted.hi = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanShifted_exact : atanS q11EdgeS001G015082F04AtanReduced = q11EdgeS001G015082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082F04AtanReduced q11EdgeS001G015082F04AtanRatio q11EdgeS001G015082F04AtanIndex q11EdgeS001G015082F04AtanSeries q11EdgeS001G015082F04AtanShifted
    q11EdgeS001G015082F04AtanIndex_exact q11EdgeS001G015082F04AtanRatio_exact q11EdgeS001G015082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F04AtanSeries.lo = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efda671e0e0ac784
  have hBridge5 : q11EdgeS001G015082F04AtanSeries.hi = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e16d11d8a25bf04
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082F04AtanSeries.lo) = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082F04AtanSeries.hi) = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082F04AtanShifted.lo = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f323804a87e7cbb3
  have hBridge17 : q11EdgeS001G015082F04AtanShifted.hi = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_245aaae538361bfa
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082F04AtanSeries.lo) = q11EdgeS001G015082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082F04AtanSeries.hi) = q11EdgeS001G015082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fa8b88ac4eecb94a : q11EdgeS001G015082F04AtanPositive.lo = N3.frac (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2fe6a49f02c0093 : q11EdgeS001G015082F04AtanPositive.hi = N3.frac (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F04AtanPositive_exact : atanP q11EdgeS001G015082F04AtanMagnitude = q11EdgeS001G015082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082F04AtanMagnitude q11EdgeS001G015082F04AtanReduced q11EdgeS001G015082F04AtanShifted q11EdgeS001G015082F04AtanPositive
    q11EdgeS001G015082F04AtanReduced_exact q11EdgeS001G015082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F04AtanMagnitude = N3.frac (34571457536551755717941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (34571457536551755717941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34083759705901755717940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082F04AtanShifted.lo = N3.frac (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f323804a87e7cbb3
  have hBridge24 : q11EdgeS001G015082F04AtanShifted.hi = N3.frac (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_245aaae538361bfa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (32498908614746471322540290774234287469558142787132206224191102149702221902693361795773518572042465597457931295643939672022402681294565561648360394682319 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F04AtanShifted.hi) = N3.frac (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (32498908612651082501042660995637122938077127987545941952689882855069676026077482555670718424561955735380066032552099911470014160887369139188800827330609 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F04AtanShifted.lo) = N3.frac (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082F04AtanPositive.lo = N3.frac (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa8b88ac4eecb94a
  have hBridge46 : q11EdgeS001G015082F04AtanPositive.hi = N3.frac (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2fe6a49f02c0093
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F04AtanShifted.hi) = q11EdgeS001G015082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F04AtanShifted.lo) = q11EdgeS001G015082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082F04AtanValue_exact : atanI q11EdgeS001G015082F04AtanArgument = q11EdgeS001G015082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082F04AtanArgument q11EdgeS001G015082F04AtanMagnitude q11EdgeS001G015082F04AtanPositive q11EdgeS001G015082F04AtanValue
    q11EdgeS001G015082F04AtanMagnitude_exact q11EdgeS001G015082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F04AtanArgument = N3.frac (34571457536551755717941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (34571457536551755717941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34571457536551755717941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F04AtanPositive.lo = N3.frac (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa8b88ac4eecb94a
  have hBridge10 : q11EdgeS001G015082F04AtanPositive.hi = N3.frac (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2fe6a49f02c0093
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711599099162 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16144377056807260738399550664191593858522175556761393936553124955613197429721739442348444566454555889354064797884181593526297363707392656521948507291384978296052645888 rfl
  have hInt13 : (68406402955431102256502839228243526867402376830858827942767617919786342781804395130621360030289934789129930930452739836303251499830028044618827895679021187256231664813 : Int) * 1099511627776 < ((1711599099162 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27799111521000198656157964090818773717242075485845989029212726683863324437508367544626301812450130310925436487229493821575407031440588847109876798308615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G015082F04AtanPositive.lo) = N3.frac (1711599099162) 1099511627776 := root129_rdn_cert (1711599099162 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711599099164 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16144377298395657479993758364550740190250192934150474787993345698327249456871052098129329798329233715681608848109127102718626550381451271303509798186226466087675887615 rfl
  have hInt17 : (68406402955471068626761497668801730052808258711571789179135460844284821016606519204647119412458584062584051054847031329143798262397396280215980238748352975572730635091 : Int) * 1099511627776 ≤ (1711599099164 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27799111279411801914563756390459627385514058108456908177772505941149272410359054888845416580575452484597892437004548312383077844766530232328315507413773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G015082F04AtanPositive.hi) = N3.frac (1711599099164) 1099511627776 := root129_rup_cert (1711599099164 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082F04AtanValue.lo = N3.frac (855799549581) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G015082F04AtanValue.hi = N3.frac (427899774791) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711599099162 : Int) * 549755813888 = (855799549581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082F04AtanPositive.lo) = q11EdgeS001G015082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711599099164 : Int) * 274877906944 = (427899774791 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082F04AtanPositive.hi) = q11EdgeS001G015082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082F04 : EV := ⟨⟨((3619134699657 : Rat) / 549755813888), ((7238269399543 : Rat) / 1099511627776)⟩, ⟨((4248243365321 : Rat) / 2199023255552), ((4248243365387 : Rat) / 2199023255552)⟩, ⟨((855799549581 : Rat) / 549755813888), ((427899774791 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G015082F04AtU_exact : edge q11EdgeS001G015082F04U q11EdgeS001G015082Y = q11EdgeS001G015082F04 := by
  refine q11Edge082_exact q11EdgeS001G015082F04U q11EdgeS001G015082Y q11EdgeS001G015082F04LogArgument q11EdgeS001G015082F04AtanArgument q11EdgeS001G015082F04LogValue q11EdgeS001G015082F04AtanValue q11EdgeS001G015082F04
    q11EdgeS001G015082F04LogArgument_exact q11EdgeS001G015082F04AtanArgument_exact q11EdgeS001G015082F04LogValue_exact q11EdgeS001G015082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F04U = N3.frac (34571457536551755717941) (5009071115120639045000) := rfl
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
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (34571457536551755717941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34571457536551755717941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082F04LogValue.lo = N3.frac (4248243365321) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082F04LogValue.hi = N3.frac (4248243365387) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248243365321 : Int) * (2199023255552 : Int) = (4248243365321 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.lo) = N3.frac (4248243365321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248243365387 : Int) * (2199023255552 : Int) = (4248243365387 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.hi) = N3.frac (4248243365387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082F04AtanValue.lo = N3.frac (855799549581) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G015082F04AtanValue.hi = N3.frac (427899774791) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248243365321 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049220109769 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049220109769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (150891285902247597889898414080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34571457536551755717941 : Int) * (2049220109769 : Int) * (150891285902247597889898414080000 : Int) = (970472959012697413452996293461173 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.lo) - (1 : Rat))) = N3.frac (970472959012697413452996293461173) (150891285902247597889898414080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (855799549581 : Int) * (4302759324556279158579134464 : Int) = (652143099690470025715078125 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.lo) = N3.frac (652143099690470025715078125) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (150891285902247597889898414080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((970472959012697413452996293461173 : Int) * 4302759324556279158579134464 + (652143099690470025715078125 : Int) * 150891285902247597889898414080000) * (11015063870864074645962584227840000 : Int) = (72514012343134514447899329422665629 : Int) * 150891285902247597889898414080000 * 4302759324556279158579134464 := rfl
  have hBridge57 : ((q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.lo)) = N3.frac (72514012343134514447899329422665629) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248243365387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049220109835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049220109835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2203012774172814929192516845568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34571457536551755717941 : Int) * (2049220109835 : Int) * (2203012774172814929192516845568000 : Int) = (14168905202041725475896229060009947 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.hi) - (1 : Rat))) = N3.frac (14168905202041725475896229060009947) (2203012774172814929192516845568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (427899774791 : Int) * (2151379662278139579289567232 : Int) = (326071549845616026787734375 : Int) * 1001814223024127809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.hi) = N3.frac (326071549845616026787734375) (2151379662278139579289567232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2203012774172814929192516845568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2203012774172814929192516845568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14168905202041725475896229060009947 : Int) * 2151379662278139579289567232 + (326071549845616026787734375 : Int) * 2203012774172814929192516845568000) * (2203012774172814929192516845568000 : Int) = (14502802469083636287326869060009947 : Int) * 2203012774172814929192516845568000 * 2151379662278139579289567232 := rfl
  have hBridge77 : ((q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.hi)) = N3.frac (14502802469083636287326869060009947) (2203012774172814929192516845568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7238269399314 : Int) * 11015063870864074645962584227840000 ≤ (72514012343134514447899329422665629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4136584963129883127368735055151104 rfl
  have hInt80 : (72514012343134514447899329422665629 : Int) * 1099511627776 < ((7238269399314 : Int)+1) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6878478907734191518593849172688895 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.lo))) = N3.frac (7238269399314) 1099511627776 := root129_rdn_cert (7238269399314 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2203012774172814929192516845568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7238269399543 : Int)-1) * 2203012774172814929192516845568000 < (14502802469083636287326869060009947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724086097694885263940548791631871 rfl
  have hInt84 : (14502802469083636287326869060009947 : Int) * 1099511627776 ≤ (7238269399543 : Int) * 2203012774172814929192516845568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1478926676477929665251968053936128 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.hi))) = N3.frac (7238269399543) 1099511627776 := root129_rup_cert (7238269399543 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082F04.g.lo = N3.frac (3619134699657) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7238269399314 : Int) * 549755813888 = (3619134699657 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.lo))) = q11EdgeS001G015082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082F04.g.hi = N3.frac (7238269399543) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7238269399543 : Int) * 1099511627776 = (7238269399543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F04AtanValue.hi))) = q11EdgeS001G015082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082F04.l.lo = N3.frac (4248243365321) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248243365321 : Int) * 2199023255552 = (4248243365321 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.lo) = q11EdgeS001G015082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082F04.l.hi = N3.frac (4248243365387) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248243365387 : Int) * 2199023255552 = (4248243365387 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F04LogValue.hi) = q11EdgeS001G015082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082F04.a.lo = N3.frac (855799549581) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855799549581 : Int) * 549755813888 = (855799549581 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G015082F04AtanValue.lo = q11EdgeS001G015082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082F04.a.hi = N3.frac (427899774791) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427899774791 : Int) * 274877906944 = (427899774791 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G015082F04AtanValue.hi = q11EdgeS001G015082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082F04_exact : edge (q11EdgeS001G015082X + frequencyEdge 4) q11EdgeS001G015082Y = q11EdgeS001G015082F04 := by
  rw [q11EdgeS001G015082F04U_exact]
  exact q11EdgeS001G015082F04AtU_exact

end Li2Lean.P0.Q11Data
end
